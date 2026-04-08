/-
# Static Initialization Analysis — Graph Construction

Constructs the dependency graph from a program, following the rules
from the paper for the simplified case of objects with val properties.

## Construction Rules (for objects)

**Nodes**: For each object `O` with properties `p₁, ..., pₙ`:
- Add `qualifier O`
- Add `property O pᵢ` for each `i`
- Add `endInit O`

**Happens-before edges** (declaration order within an object):
- `qualifier O → property O p₁`
- `property O pᵢ → property O pᵢ₊₁`
- `property O pₙ → endInit O`

**Access edges** (from the paper: "the information from v flows to u"):
- If `O.pᵢ`'s initializer accesses `O'.q`, add `property O pᵢ ← property O' q`
  (i.e., an edge from `property O' q` to `property O pᵢ` with kind `access`)

**May-happen-before edges** (lazy init triggers):
- For each access edge targeting a property `O'.q` from a node in entity `O`,
  where `O ≠ O'`: add `endInit O' → (first node in O with an outgoing access
  to O')` with kind `mayHappenBefore`.
  Simplified: `endInit O' → qualifier O` via `mayHappenBefore`.

  Actually, the paper says: find the **first** node with an outgoing access edge
  along the happens-before chain from `qualifier O`, and connect `endInit O'`
  to the target of that access edge's enclosing entity's `endInit` node.

  For our simplified model: if object `O` has any property that accesses
  object `O'`, add `endInit O' →ₘ qualifier O` (may-happen-before), meaning
  O' may be fully initialized before O starts.
-/
import TAPL.StaticInit.Graph

namespace TAPL.StaticInit

/-- Build the nodes for a single object declaration. -/
def buildObjNodes (obj : ObjDecl) : List Node :=
  [.qualifier obj.name] ++
  obj.props.map (.property obj.name ·.name) ++
  [.endInit obj.name]

/-- Build the happens-before edges for declaration order within an object. -/
def buildHBEdges (obj : ObjDecl) : List Edge :=
  match obj.props with
  | [] => [{ src := .qualifier obj.name, dst := .endInit obj.name,
             kind := .happensBefore }]
  | p :: ps =>
    let first := { src := .qualifier obj.name,
                   dst := .property obj.name p.name,
                   kind := .happensBefore }
    let chain := (p :: ps).zip ps |>.map fun (a, b) =>
      { src := .property obj.name a.name,
        dst := .property obj.name b.name,
        kind := .happensBefore }
    let last := { src := .property obj.name ((p :: ps).getLast (by simp)).name,
                  dst := .endInit obj.name,
                  kind := .happensBefore }
    [first] ++ chain ++ [last]

/-- Build the access edges for a single object: for each property whose
    initializer references another object's property, add an access edge
    from the referenced property to the current property. -/
def buildAccessEdges (obj : ObjDecl) : List Edge :=
  obj.props.flatMap fun prop =>
    prop.init.map fun (tgtObj, tgtProp) =>
      { src := .property tgtObj tgtProp,
        dst := .property obj.name prop.name,
        kind := .access }

/-- Compute cross-object dependencies: which objects does `obj` depend on? -/
def crossObjectDeps (obj : ObjDecl) : List ObjName :=
  obj.crossAccesses.map (·.2.1)

/-- Build the may-happen-before edges for an object.
    For each object `O'` that `obj` accesses, add an edge
    `endInit O' → qualifier obj.name` (may-happen-before).
    This models the fact that O' may be fully initialized before obj starts. -/
def buildMHBEdges (obj : ObjDecl) : List Edge :=
  (crossObjectDeps obj).map fun dep =>
    { src := .endInit dep,
      dst := .qualifier obj.name,
      kind := .mayHappenBefore }

/-- Build the complete dependency graph for a program. -/
def buildGraph (P : Program) : DepGraph where
  nodes := P.flatMap buildObjNodes
  edges := P.flatMap buildHBEdges ++ P.flatMap buildAccessEdges ++ P.flatMap buildMHBEdges

end TAPL.StaticInit
