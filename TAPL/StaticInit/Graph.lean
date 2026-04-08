/-
# Static Initialization Analysis — Dependency Graph

Defines the dependency call graph used for static analysis.
The graph has three kinds of edges:
- **Access** (blue): data flows from the target to the source
- **HappensBefore** (red): the source event is guaranteed to precede the target
- **MayHappenBefore** (green): the source event may precede the target under
  some initialization order
-/
import TAPL.StaticInit.Defs

namespace TAPL.StaticInit

/-- Nodes in the dependency graph. -/
inductive Node where
  /-- Beginning of object `o`'s initialization (QualifierNode). -/
  | qualifier (o : ObjName)
  /-- Property `p` of object `o` (PropertyNode). -/
  | property (o : ObjName) (p : PropName)
  /-- End of object `o`'s initialization (EndInitializationNode). -/
  | endInit (o : ObjName)
  deriving DecidableEq, Repr

/-- The enclosing entity (object) of a node. -/
def Node.enclosing : Node → ObjName
  | .qualifier o => o
  | .property o _ => o
  | .endInit o => o

/-- Whether a node is a property node. -/
def Node.isProperty : Node → Bool
  | .property _ _ => true
  | _ => false

/-- Edge kinds in the dependency graph. -/
inductive EdgeKind where
  /-- Information flow: the value at the target is used by the source. -/
  | access
  /-- Guaranteed temporal ordering. -/
  | happensBefore
  /-- Possible temporal ordering (under some init order). -/
  | mayHappenBefore
  deriving DecidableEq, Repr

/-- A directed edge in the dependency graph. -/
structure Edge where
  src : Node
  dst : Node
  kind : EdgeKind
  deriving DecidableEq, Repr

/-- The dependency graph. -/
structure DepGraph where
  nodes : List Node
  edges : List Edge

/-- Whether there is a direct edge of any kind from `u` to `v`. -/
def DepGraph.hasEdge (G : DepGraph) (u v : Node) : Prop :=
  ∃ e ∈ G.edges, e.src = u ∧ e.dst = v

/-- Whether there is a direct edge of a specific kind from `u` to `v`. -/
def DepGraph.hasEdgeOfKind (G : DepGraph) (u v : Node) (k : EdgeKind) : Prop :=
  ∃ e ∈ G.edges, e.src = u ∧ e.dst = v ∧ e.kind = k

/-- Mixed-edge reachability: `u` can reach `v` by following edges of any kind. -/
inductive DepGraph.MixedReachable (G : DepGraph) : Node → Node → Prop where
  | refl (u : Node) : G.MixedReachable u u
  | step (u v w : Node) : G.hasEdge u v → G.MixedReachable v w →
      G.MixedReachable u w

/-- A mixed-edge path from `u` to `v` (as a list of intermediate nodes). -/
inductive DepGraph.MixedPath (G : DepGraph) : Node → Node → List Node → Prop where
  | nil (u : Node) : G.MixedPath u u []
  | cons (u v w : Node) (path : List Node) :
      G.hasEdge u v → G.MixedPath v w path → G.MixedPath u w (v :: path)

/-- A node `u` lies on a mixed-edge cycle: there is a non-trivial path from `u`
    back to `u`. -/
def DepGraph.onMixedCycle (G : DepGraph) (u : Node) : Prop :=
  ∃ v path, G.hasEdge u v ∧ G.MixedPath v u path

/-- The "uninitialized property" condition: a property node `u` may be
    uninitialized if it lies on a mixed-edge cycle.

    Within a single object, HB edges form a DAG (a chain), so the only
    same-object cycles involve an access edge going "backwards" in declaration
    order — corresponding to a forward reference like `val a = A.b; val b = 1`.
    Cross-object cycles correspond to the mutual-dependency scenarios described
    in the paper. -/
def DepGraph.mayBeUninitializedNode (G : DepGraph) (u : Node) : Prop :=
  u.isProperty ∧ G.onMixedCycle u

/-- Two enclosing entities `o₁` and `o₂` have a mutual trigger cycle in the
    graph: there is a mixed-edge cycle passing through nodes of both entities.

    This is a necessary condition for deadlock under concurrent lazy
    initialization, but the current formalization has no concurrency model,
    so this is purely a graph-structural property. -/
def DepGraph.hasMutualTriggerCycle (G : DepGraph) (o₁ o₂ : ObjName) : Prop :=
  o₁ ≠ o₂ ∧
  ∃ u v path₁ path₂,
    u.enclosing = o₁ ∧ v.enclosing = o₂ ∧
    G.MixedPath u v path₁ ∧ G.MixedPath v u path₂

/-! ## Triggering Relations -/

/-- Object `o₁` directly triggers `o₂`: some property of `o₁` accesses a
    property of `o₂` (and `o₁ ≠ o₂`). -/
def directlyTriggers (P : Program) (o₁ o₂ : ObjName) : Prop :=
  o₁ ≠ o₂ ∧ ∃ obj ∈ P, obj.name = o₁ ∧
    ∃ prop ∈ obj.props, ∃ acc ∈ prop.init, acc.1 = o₂

/-- Transitive triggering: initializing `o₁` will (possibly transitively)
    trigger initialization of `o₂`. -/
inductive transitivelyTriggers (P : Program) : ObjName → ObjName → Prop where
  | single : directlyTriggers P o₁ o₂ → transitivelyTriggers P o₁ o₂
  | trans : directlyTriggers P o₁ o₂ → transitivelyTriggers P o₂ o₃ →
      transitivelyTriggers P o₁ o₃

/-- Mutual triggering: `o₁` transitively triggers `o₂` and vice versa.

    This is a necessary condition for deadlock under concurrent lazy
    initialization (e.g. JVM class loading with synchronized blocks),
    but the current formalization has no concurrency model. -/
def hasMutualTrigger (P : Program) (o₁ o₂ : ObjName) : Prop :=
  o₁ ≠ o₂ ∧ transitivelyTriggers P o₁ o₂ ∧ transitivelyTriggers P o₂ o₁

end TAPL.StaticInit
