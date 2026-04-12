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
  refine ⟨⟨.property o' q, .property objIdx propIdx, .access⟩, ?_, rfl, rfl⟩
  simp only [buildGraph, List.mem_append, List.mem_flatMap]
  left; right
  exact ⟨(obj, objIdx), List.mk_mem_zipIdx_iff_getElem?.mpr hObj,
    List.mem_flatMap.mpr ⟨(prop, propIdx), List.mk_mem_zipIdx_iff_getElem?.mpr hProp,
      List.mem_map.mpr ⟨(o', q), hAcc, rfl⟩⟩⟩

/-- A may-happen-before edge is in `buildGraph P` if the corresponding
    cross-object dependency exists. -/
lemma mhb_edge_in_graph (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj)
    (o' : Nat) (hDep : o' ∈ crossObjectDeps objIdx obj) :
    (buildGraph P).hasEdge (.endInit o') (.qualifier objIdx) := by
  refine ⟨⟨.endInit o', .qualifier objIdx, .mayHappenBefore⟩, ?_, rfl, rfl⟩
  simp only [buildGraph, List.mem_append, List.mem_flatMap]
  right
  exact ⟨(obj, objIdx), List.mk_mem_zipIdx_iff_getElem?.mpr hObj,
    List.mem_map.mpr ⟨o', hDep, rfl⟩⟩

private lemma hb_edge_mem {P : Program} {objIdx : Nat} {obj : ObjDecl}
    (hObj : P[objIdx]? = some obj) {e : Edge} (hE : e ∈ buildHBEdges objIdx obj) :
    e ∈ (buildGraph P).edges := by
  simp only [buildGraph, List.mem_append, List.mem_flatMap]
  left; left
  exact ⟨(obj, objIdx), List.mk_mem_zipIdx_iff_getElem?.mpr hObj, hE⟩

/-- The qualifier-to-first-property HB edge exists. -/
lemma hb_qualifier_first (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) (hNonempty : 0 < obj.props.length) :
    (buildGraph P).hasEdge (.qualifier objIdx) (.property objIdx 0) := by
  refine ⟨⟨.qualifier objIdx, .property objIdx 0, .happensBefore⟩, hb_edge_mem hObj ?_, rfl, rfl⟩
  cases h : obj.props.length with
  | zero => omega
  | succ n => simp [buildHBEdges, h]

/-- The qualifier-to-endInit HB edge exists when the object has no properties. -/
lemma hb_qualifier_endInit_empty (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) (hEmpty : obj.props = []) :
    (buildGraph P).hasEdge (.qualifier objIdx) (.endInit objIdx) := by
  refine ⟨⟨.qualifier objIdx, .endInit objIdx, .happensBefore⟩, hb_edge_mem hObj ?_, rfl, rfl⟩
  simp [buildHBEdges, hEmpty]

/-- Consecutive property HB edge. -/
lemma hb_consecutive (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj)
    (i : Nat) (hi : i + 1 < obj.props.length) :
    (buildGraph P).hasEdge
      (.property objIdx i) (.property objIdx (i + 1)) := by
  refine ⟨⟨.property objIdx i, .property objIdx (i + 1), .happensBefore⟩,
    hb_edge_mem hObj ?_, rfl, rfl⟩
  cases h : obj.props.length with
  | zero => omega
  | succ n =>
    simp only [buildHBEdges, h]
    apply List.mem_append_left
    apply List.mem_append_right
    rw [List.mem_map]
    exact ⟨i, List.mem_range.mpr (by rw [h] at hi; omega), rfl⟩

/-- The last-property-to-endInit HB edge exists. -/
lemma hb_last_endInit (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) (hNonempty : 0 < obj.props.length) :
    (buildGraph P).hasEdge
      (.property objIdx (obj.props.length - 1))
      (.endInit objIdx) := by
  refine ⟨⟨.property objIdx (obj.props.length - 1), .endInit objIdx, .happensBefore⟩,
    hb_edge_mem hObj ?_, rfl, rfl⟩
  cases h : obj.props.length with
  | zero => omega
  | succ n =>
    simp only [buildHBEdges, h, Nat.add_sub_cancel]
    apply List.mem_append_right
    simp

end TAPL.StaticInit
