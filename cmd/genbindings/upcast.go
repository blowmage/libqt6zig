package main

import (
	"slices"
	"strings"
)

// Converting a pointer to a base class is only a reinterpretation of the
// pointer when the base subobject shares the derived object's address. That is
// true for the first declared base and false for every base after it: the C++
// compiler adds the subobject's offset, and nothing outside the C++ compiler
// knows what that offset is.
//
// QWidget derives from QObject and QPaintDevice, so every widget holds its
// QPaintDevice subobject at a nonzero offset. Casting the pointer in Zig with
// @ptrCast leaves the offset out, and the result is not a valid QPaintDevice.
//
// For those conversions the generator emits a helper into the C ABI
//
//	QPaintDevice* QWidget_AsQPaintDevice(QWidget* self) {
//	    return static_cast<QPaintDevice*>(self);
//	}
//
// and routes the call sites through it, in both the receiver position
// (a method inherited from the second base) and the argument position
// (a derived object passed where the second base is expected).

// upcastHop is one static_cast<> from a class to a direct base of it that does
// not share the class's address.
type upcastHop struct {
	Derived string
	Base    string
}

// CabiName returns the C ABI name of the helper function for this hop.
func (h upcastHop) CabiName() string {
	return cabiClassName(h.Derived) + "_As" + cabiClassName(h.Base)
}

// adjustedBases holds every class that is reached from some other class only
// across a nonzero-offset base. Converting to one of these depends on the
// concrete type of the source, so the conversion cannot be written at a call
// site that accepts `anytype` - it is dispatched through the source class's own
// _as_ method instead.
var adjustedBases = map[string]struct{}{}

// indexUpcasts finds the base classes whose conversions need an offset
// adjustment. It must run after every type is registered and before anything is
// emitted.
func indexUpcasts() {
	clear(adjustedBases)

	for _, cinfo := range KnownClassnames {
		className := cinfo.Class.ClassName
		if className == "" {
			continue
		}

		for _, base := range knownAncestors(className) {
			if len(upcastChain(className, base)) > 0 {
				adjustedBases[base] = struct{}{}
			}
		}
	}
}

// isAdjustedBase reports whether conversions to this class are dispatched
// through the source class's _as_ method.
func isAdjustedBase(className string) bool {
	_, ok := adjustedBases[canonicalClassName(className)]
	return ok
}

// canonicalClassName resolves a base class name to the name the class was
// registered under, so that the short name of an inner class and its qualified
// name compare equal.
func canonicalClassName(className string) string {
	if cinfo, ok := KnownClassnames[className]; ok && cinfo.Class.ClassName != "" {
		return cinfo.Class.ClassName
	}

	return className
}

// upcastableBase reports whether a base class can be named by a C ABI upcast
// helper. Reprojected and template types have no C ABI struct to point at.
func upcastableBase(className string) bool {
	if className == "" || strings.Contains(className, "<") {
		return false
	}

	if !IsKnownClass(className) || !AllowClass(className) || cabiPreventStructDeclaration(className) {
		return false
	}

	return true
}

// knownAncestors lists every base class of className that has a C ABI
// projection, closest first.
func knownAncestors(className string) []string {
	var ret []string
	seen := map[string]struct{}{}

	var walk func(string)
	walk = func(name string) {
		cinfo, ok := KnownClassnames[name]
		if !ok {
			return
		}

		for _, base := range cinfo.Class.DirectInherits {
			if !upcastableBase(base) {
				continue
			}

			base = canonicalClassName(base)
			if _, dup := seen[base]; dup {
				continue
			}

			seen[base] = struct{}{}
			ret = append(ret, base)
			walk(base)
		}
	}
	walk(className)

	return ret
}

// classUpcastHops lists the conversions that this class has to provide to the
// C ABI, one for each direct base that sits at a nonzero offset.
func classUpcastHops(c *CppClass) []upcastHop {
	var ret []upcastHop

	for _, base := range c.NonZeroOffsetBases {
		if !upcastableBase(base) {
			continue
		}

		ret = append(ret, upcastHop{Derived: c.ClassName, Base: canonicalClassName(base)})
	}

	return ret
}

// upcastChain returns the helper hops that convert a pointer to `from` into a
// pointer to `to`. It returns nil when `to` is reachable across zero-offset
// bases only: single inheritance, and the first base of a multiply-inheriting
// class, both stay a plain @ptrCast.
func upcastChain(from, to string) []upcastHop {
	chain, _ := searchUpcastChain(canonicalClassName(from), canonicalClassName(to), map[string]struct{}{})
	return chain
}

func searchUpcastChain(from, to string, visiting map[string]struct{}) ([]upcastHop, bool) {
	if from == to {
		return nil, true
	}

	if _, ok := visiting[from]; ok {
		return nil, false // Already on the current path
	}

	cinfo, ok := KnownClassnames[from]
	if !ok {
		return nil, false
	}

	visiting[from] = struct{}{}
	defer delete(visiting, from)

	var best []upcastHop
	var found bool

	for _, base := range cinfo.Class.DirectInherits {
		rest, ok := searchUpcastChain(canonicalClassName(base), to, visiting)
		if !ok {
			continue
		}

		var chain []upcastHop
		if slices.Contains(cinfo.Class.NonZeroOffsetBases, base) {
			if !upcastableBase(base) {
				continue // No helper can be emitted for this step
			}

			chain = append(chain, upcastHop{Derived: from, Base: canonicalClassName(base)})
		}
		chain = append(chain, rest...)

		// Prefer the route that needs the fewest adjustments. Ties keep the
		// earliest declared base, so the output stays deterministic.
		if !found || len(chain) < len(best) {
			best, found = chain, true
		}
	}

	return best, found
}

// zigUpcastTargets lists the base classes for which this class needs to provide
// a Zig _as_ method, closest first. The class itself is included when it is one
// of them, so that passing it where its own type is expected uses the same call
// as passing any of its subclasses.
func zigUpcastTargets(className string) []string {
	var ret []string

	if isAdjustedBase(className) {
		ret = append(ret, canonicalClassName(className))
	}

	for _, base := range knownAncestors(className) {
		if isAdjustedBase(base) {
			ret = append(ret, base)
		}
	}

	return ret
}

// renderZigUpcast writes the Zig expression that converts ptrExpr, a pointer to
// `from`, into a pointer to `to`. Steps that stay within zero-offset bases are
// plain @ptrCast; the rest go through the C ABI helpers.
func renderZigUpcast(from string, chain []upcastHop, to, ptrExpr string) string {
	expr := ptrExpr
	current := canonicalClassName(from)

	for _, hop := range chain {
		if current != hop.Derived {
			expr = "@ptrCast(" + expr + ")"
		}

		expr = "qtc." + hop.CabiName() + "(" + expr + ")"
		current = hop.Base
	}

	if current != canonicalClassName(to) {
		expr = "@ptrCast(" + expr + ")"
	}

	return expr
}
