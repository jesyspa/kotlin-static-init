/-
# Static Initialization Analysis — Program Syntax

A custom elaborator for writing programs with named objects and properties.
Names are resolved to indices at elaboration time.

## Usage

```
prog[
  object A
    val a := B.b
    val x
  object B
    val b := A.a
]
```

- `object Name ...` declares an object; index = declaration order.
- `val name := X.y, Z.w` declares a property whose initializer accesses
  `X.y` and `Z.w`; property index = declaration order within the object.
- `val name` (no `:=`) declares a literal property (no dependencies).

Names are resolved to numeric indices. Duplicate or undefined names are
reported as elaboration errors.
-/
import TAPL.StaticInit.Defs
import Lean

namespace TAPL.StaticInit

open Lean Elab Term

declare_syntax_cat prog_acc
declare_syntax_cat prog_prop
declare_syntax_cat prog_obj

-- An access is a dotted name like B.b, parsed as a single ident
syntax ident : prog_acc

syntax "val " ident " := " sepBy1(prog_acc, ", ") : prog_prop
syntax "val " ident : prog_prop

syntax "object " ident prog_prop* : prog_obj

syntax:max "prog[" prog_obj* "]" : term

/-- Split a dotted name into exactly two components, returning (obj, prop). -/
private def splitAccess (stx : TSyntax `ident) :
    TermElabM (Name × Name × TSyntax `ident) := do
  let name := stx.getId
  match name with
  | .str (.str .anonymous obj) prop =>
    return (Name.mkSimple obj, Name.mkSimple prop, stx)
  | _ =>
    throwErrorAt stx s!"prog: expected 'Object.property', got '{name}'"

private def resolveProgram (objs : Array (TSyntax `prog_obj)) :
    TermElabM (TSyntax `term) := do
  -- Phase 1: Parse declarations
  let mut objEntries : Array (TSyntax `ident × Array (TSyntax `ident × Array (TSyntax `prog_acc))) := #[]
  for obj in objs do
    match obj with
    | `(prog_obj| object $oname:ident $props*) =>
      let mut propEntries : Array (TSyntax `ident × Array (TSyntax `prog_acc)) := #[]
      for prop in props do
        match prop with
        | `(prog_prop| val $pname:ident := $accs,*) =>
          propEntries := propEntries.push (pname, accs.getElems)
        | `(prog_prop| val $pname:ident) =>
          propEntries := propEntries.push (pname, #[])
        | _ => throwUnsupportedSyntax
      objEntries := objEntries.push (oname, propEntries)
    | _ => throwUnsupportedSyntax

  -- Phase 2: Build object name → index map
  let mut objMap : Std.HashMap Name Nat := {}
  for h : i in [:objEntries.size] do
    let (oname, _) := objEntries[i]
    let n := oname.getId
    if objMap.contains n then
      throwErrorAt oname s!"prog: duplicate object name '{n}'"
    objMap := objMap.insert n i

  -- Phase 3: Build property name → index maps (one per object)
  let mut propMaps : Array (Std.HashMap Name Nat) := #[]
  for (oname, props) in objEntries do
    let mut pm : Std.HashMap Name Nat := {}
    for h : j in [:props.size] do
      let (pname, _) := props[j]
      let n := pname.getId
      if pm.contains n then
        throwErrorAt pname s!"prog: duplicate property '{n}' in object '{oname.getId}'"
      pm := pm.insert n j
    propMaps := propMaps.push pm

  -- Phase 4: Resolve references and build Program syntax
  let mut objSyntax : Array (TSyntax `term) := #[]
  for h : i in [:objEntries.size] do
    let (_, props) := objEntries[i]
    let mut propSyntax : Array (TSyntax `term) := #[]
    for (_, accs) in props do
      let mut accSyntax : Array (TSyntax `term) := #[]
      for acc in accs do
        match acc with
        | `(prog_acc| $ref:ident) =>
          let (oN, pN, stx) ← splitAccess ref
          let some oi := objMap[oN]?
            | throwErrorAt stx s!"prog: unknown object '{oN}'"
          let some pm := propMaps[oi]?
            | throwErrorAt stx "prog: internal error"
          let some pi := pm[pN]?
            | throwErrorAt stx s!"prog: unknown property '{pN}' in object '{oN}'"
          accSyntax := accSyntax.push (← `(($(quote oi), $(quote pi))))
        | _ => throwUnsupportedSyntax
      propSyntax := propSyntax.push (← `(PropDecl.mk [$accSyntax,*]))
    objSyntax := objSyntax.push (← `(ObjDecl.mk [$propSyntax,*]))

  `(([$objSyntax,*] : Program))

elab_rules : term
  | `(prog[ $objs* ]) => do
    let stx ← resolveProgram objs
    elabTerm stx none

end TAPL.StaticInit
