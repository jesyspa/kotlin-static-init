/-
# Static Initialization Analysis — Graph Edge Membership

Lemmas establishing that edges produced by `buildGraph` are present in the
dependency graph: access edges, may-happen-before edges, and happens-before
edges (qualifier→first, consecutive, last→endInit).
-/
import TAPL.StaticInit.Graph.Construction

namespace TAPL.StaticInit

/-! ## Graph Edge Membership -/

/-- An access edge is in `buildGraph P` if the corresponding property access
    exists in the program. -/
lemma access_edge_in_graph (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj)
    (propIdx : Nat) (prop : PropDecl) (hProp : obj.props[propIdx]? = some prop)
    (o' : Nat) (q : Nat) (hAcc : (o', q) ∈ prop.init) :
    (buildGraph P).hasEdge (.property o' q) (.property objIdx propIdx) := by
  sorry

/-- A may-happen-before edge is in `buildGraph P` if the corresponding
    cross-object dependency exists. -/
lemma mhb_edge_in_graph (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj)
    (o' : Nat) (hDep : o' ∈ crossObjectDeps objIdx obj) :
    (buildGraph P).hasEdge (.endInit o') (.qualifier objIdx) := by
  sorry

private lemma hb_edge_mem {P : Program} {objIdx : Nat} {obj : ObjDecl}
    (hObj : P[objIdx]? = some obj) {e : Edge} (hE : e ∈ buildHBEdges objIdx obj) :
    e ∈ (buildGraph P).edges := by
  sorry

/-- The qualifier-to-first-property HB edge exists. -/
lemma hb_qualifier_first (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) (hNonempty : 0 < obj.props.length) :
    (buildGraph P).hasEdge (.qualifier objIdx) (.property objIdx 0) := by
  sorry

/-- The qualifier-to-endInit HB edge exists when the object has no properties. -/
lemma hb_qualifier_endInit_empty (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) (hEmpty : obj.props = []) :
    (buildGraph P).hasEdge (.qualifier objIdx) (.endInit objIdx) := by
  sorry

/-- Consecutive property HB edge. -/
lemma hb_consecutive (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj)
    (i : Nat) (hi : i + 1 < obj.props.length) :
    (buildGraph P).hasEdge
      (.property objIdx i) (.property objIdx (i + 1)) := by
  sorry

/-- The last-property-to-endInit HB edge exists. -/
lemma hb_last_endInit (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) (hNonempty : 0 < obj.props.length) :
    (buildGraph P).hasEdge
      (.property objIdx (obj.props.length - 1))
      (.endInit objIdx) := by
  sorry

end TAPL.StaticInit
