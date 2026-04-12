/-
# Static Initialization Analysis — Graph Construction

Constructs the dependency graph from a program, following the rules
from the paper for the simplified case of objects with val properties.

## Construction Rules (for objects)

**Nodes**: For each object at index `i` with `n` properties:
- Add `qualifier i`
- Add `property i j` for each `j ∈ [0, n)`
- Add `endInit i`

**Happens-before edges** (declaration order within an object):
- `qualifier i → property i 0`
- `property i j → property i (j+1)`
- `property i (n-1) → endInit i`

**Access edges** (from the paper: "the information from v flows to u"):
- If object `i`'s property `j`'s initializer accesses object `i'`'s property `j'`,
  add `property i' j' → property i j` (access edge)

**May-happen-before edges** (lazy init triggers):
- For each distinct object `i'` that object `i` accesses, add
  `endInit i' →ₘ qualifier i` (may-happen-before)
-/
import TAPL.StaticInit.Graph.Graph

namespace TAPL.StaticInit

/-- Build the nodes for a single object declaration at index `objIdx`. -/
def buildObjNodes (objIdx : Nat) (obj : ObjDecl) : List Node :=
  [.qualifier objIdx] ++
  (List.range obj.props.length).map (.property objIdx ·) ++
  [.endInit objIdx]

/-- Build the happens-before edges for declaration order within an object. -/
def buildHBEdges (objIdx : Nat) (obj : ObjDecl) : List Edge :=
  match obj.props.length with
  | 0 => [{ src := .qualifier objIdx, dst := .endInit objIdx,
             kind := .happensBefore }]
  | n + 1 =>
    let first := { src := .qualifier objIdx,
                   dst := .property objIdx 0,
                   kind := .happensBefore }
    let chain := (List.range n).map fun i =>
      { src := .property objIdx i,
        dst := .property objIdx (i + 1),
        kind := .happensBefore }
    let last := { src := .property objIdx n,
                  dst := .endInit objIdx,
                  kind := .happensBefore }
    [first] ++ chain ++ [last]

/-- Build the access edges for a single object at index `objIdx`: for each
    property whose initializer references another object's property, add an
    access edge from the referenced property to the current property. -/
def buildAccessEdges (objIdx : Nat) (obj : ObjDecl) : List Edge :=
  obj.props.zipIdx.flatMap fun (prop, propIdx) =>
    prop.init.map fun (tgtObj, tgtProp) =>
      { src := .property tgtObj tgtProp,
        dst := .property objIdx propIdx,
        kind := .access }

/-- Compute cross-object dependencies: which objects does `obj` depend on? -/
def crossObjectDeps (objIdx : Nat) (obj : ObjDecl) : List Nat :=
  (obj.crossAccesses objIdx).map (·.2.1)

/-- Build the may-happen-before edges for an object at index `objIdx`.
    For each object `dep` that `obj` accesses, add an edge
    `endInit dep → qualifier objIdx` (may-happen-before). -/
def buildMHBEdges (objIdx : Nat) (obj : ObjDecl) : List Edge :=
  (crossObjectDeps objIdx obj).map fun dep =>
    { src := .endInit dep,
      dst := .qualifier objIdx,
      kind := .mayHappenBefore }

/-- Build the complete dependency graph for a program. -/
def buildGraph (P : Program) : DepGraph where
  nodes := P.zipIdx.flatMap fun (obj, i) => buildObjNodes i obj
  edges := P.zipIdx.flatMap (fun (obj, i) => buildHBEdges i obj) ++
           P.zipIdx.flatMap (fun (obj, i) => buildAccessEdges i obj) ++
           P.zipIdx.flatMap (fun (obj, i) => buildMHBEdges i obj)

end TAPL.StaticInit
