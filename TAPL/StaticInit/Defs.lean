/-
# Static Initialization Analysis — Source Language

A simplified model of a Kotlin/JVM-like language with singleton objects
and val properties.  We focus on the core phenomenon: cyclic initialization
dependencies between objects can cause properties to be read before they
are initialized.

Objects and properties are identified by their position (index) in the
program and object respectively, eliminating the need for name-based lookup.
-/
import Mathlib.Data.List.Basic

namespace TAPL.StaticInit

/-- A reference to another object's property in an initializer.
    First component is the object index, second is the property index. -/
abbrev PropAccess := Nat × Nat

/-- A val property declaration: `val <prop> = init`.
    The initializer is modeled as a list of property accesses (dependencies).
    Literal values have no dependencies, so they are represented as `[]`. -/
structure PropDecl where
  init : List PropAccess
  deriving DecidableEq, Repr

/-- An object declaration: `object { props }`. -/
structure ObjDecl where
  props : List PropDecl
  deriving DecidableEq, Repr

/-- A program is a list of object declarations. -/
abbrev Program := List ObjDecl

/-- All cross-object accesses from a given object's declarations:
    triples `(srcPropIdx, tgtObjIdx, tgtPropIdx)` where `srcPropIdx` is
    a property of the object whose initializer accesses the target. -/
def ObjDecl.crossAccesses (objIdx : Nat) (obj : ObjDecl) :
    List (Nat × Nat × Nat) :=
  obj.props.zipIdx.flatMap fun (prop, propIdx) =>
    (prop.init.filter (·.1 != objIdx)).map fun (tgtObj, tgtProp) =>
      (propIdx, tgtObj, tgtProp)

/-- A program is well-formed if all property accesses refer to objects and
    properties that exist (indices are in range). -/
structure Program.WellFormed (P : Program) : Prop where
  accessesValid : ∀ (i : Nat) (obj : ObjDecl), P[i]? = some obj →
    ∀ (prop : PropDecl), prop ∈ obj.props →
      ∀ (acc : PropAccess), acc ∈ prop.init →
        ∃ (tgt : ObjDecl), P[acc.1]? = some tgt ∧
          acc.2 < tgt.props.length

end TAPL.StaticInit
