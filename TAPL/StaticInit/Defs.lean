/-
# Static Initialization Analysis — Source Language

A simplified model of a Kotlin/JVM-like language with singleton objects
and val properties.  We focus on the core phenomenon: cyclic initialization
dependencies between objects can cause properties to be read before they
are initialized.
-/
import Mathlib.Data.List.Basic

namespace TAPL.StaticInit

/-- Object names. -/
abbrev ObjName := String

/-- Property names. -/
abbrev PropName := String

/-- A reference to another object's property in an initializer. -/
abbrev PropAccess := ObjName × PropName

/-- A val property declaration: `val name = init`.
    The initializer is modeled as a list of property accesses (dependencies).
    Literal values have no dependencies, so they are represented as `[]`. -/
structure PropDecl where
  name : PropName
  init : List PropAccess
  deriving DecidableEq, Repr

/-- An object declaration: `object name { decls }`. -/
structure ObjDecl where
  name : ObjName
  props : List PropDecl
  deriving DecidableEq, Repr

/-- A program is a list of object declarations. -/
abbrev Program := List ObjDecl

/-- The set of object names declared in a program. -/
def Program.objNames (P : Program) : List ObjName :=
  P.map ObjDecl.name

/-- Look up an object declaration by name. -/
def Program.findObj (P : Program) (o : ObjName) : Option ObjDecl :=
  P.find? (·.name == o)

/-- All cross-object accesses from a given object's declarations:
    pairs `(srcProp, tgtObj, tgtProp)` where `srcProp` is a property of the
    object whose initializer accesses `tgtObj.tgtProp`. -/
def ObjDecl.crossAccesses (obj : ObjDecl) :
    List (PropName × ObjName × PropName) :=
  obj.props.flatMap fun prop =>
    (prop.init.filter (·.1 != obj.name)).map fun (tgtObj, tgtProp) =>
      (prop.name, tgtObj, tgtProp)

/-- A program is well-formed if object names are distinct and all property
    accesses refer to objects and properties that exist. -/
structure Program.WellFormed (P : Program) : Prop where
  namesDistinct : P.objNames.Nodup
  accessesValid : ∀ (obj : ObjDecl), obj ∈ P →
    ∀ (prop : PropDecl), prop ∈ obj.props →
      ∀ (acc : PropAccess), acc ∈ prop.init →
        ∃ (tgt : ObjDecl), tgt ∈ P ∧ tgt.name = acc.1 ∧
          ∃ (tp : PropDecl), tp ∈ tgt.props ∧ tp.name = acc.2

end TAPL.StaticInit
