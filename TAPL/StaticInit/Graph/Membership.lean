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
  unfold DepGraph.hasEdge buildGraph
  refine ⟨{ src := .property o' q, dst := .property objIdx propIdx, kind := .access },
    ?_, rfl, rfl⟩
  apply List.mem_append_left; apply List.mem_append_right
  rw [List.mem_flatMap]
  exact ⟨(obj, objIdx), List.mk_mem_zipIdx_iff_getElem?.mpr hObj,
    List.mem_flatMap_of_mem (List.mk_mem_zipIdx_iff_getElem?.mpr hProp)
      (List.mem_map.mpr ⟨(o', q), hAcc, rfl⟩)⟩

/-- A may-happen-before edge is in `buildGraph P` if the corresponding
    cross-object dependency exists. -/
lemma mhb_edge_in_graph (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj)
    (o' : Nat) (hDep : o' ∈ crossObjectDeps objIdx obj) :
    (buildGraph P).hasEdge (.endInit o') (.qualifier objIdx) := by
  unfold DepGraph.hasEdge buildGraph
  refine ⟨{ src := .endInit o', dst := .qualifier objIdx, kind := .mayHappenBefore },
    ?_, rfl, rfl⟩
  apply List.mem_append_right
  rw [List.mem_flatMap]
  exact ⟨(obj, objIdx), List.mk_mem_zipIdx_iff_getElem?.mpr hObj,
    List.mem_map.mpr ⟨o', hDep, rfl⟩⟩

private lemma hb_edge_mem {P : Program} {objIdx : Nat} {obj : ObjDecl}
    (hObj : P[objIdx]? = some obj) {e : Edge} (hE : e ∈ buildHBEdges objIdx obj) :
    e ∈ (buildGraph P).edges := by
  unfold buildGraph
  apply List.mem_append_left; apply List.mem_append_left
  exact List.mem_flatMap_of_mem (List.mk_mem_zipIdx_iff_getElem?.mpr hObj) hE

/-- The qualifier-to-first-property HB edge exists. -/
lemma hb_qualifier_first (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) (hNonempty : 0 < obj.props.length) :
    (buildGraph P).hasEdge (.qualifier objIdx) (.property objIdx 0) := by
  unfold DepGraph.hasEdge
  refine ⟨{ src := .qualifier objIdx, dst := .property objIdx 0, kind := .happensBefore },
    ?_, rfl, rfl⟩
  apply hb_edge_mem hObj
  simp [buildHBEdges]
  cases h : obj.props.length with
  | zero => omega
  | succ n => left

/-- The qualifier-to-endInit HB edge exists when the object has no properties. -/
lemma hb_qualifier_endInit_empty (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) (hEmpty : obj.props = []) :
    (buildGraph P).hasEdge (.qualifier objIdx) (.endInit objIdx) := by
  unfold DepGraph.hasEdge
  refine ⟨{ src := .qualifier objIdx, dst := .endInit objIdx, kind := .happensBefore },
    ?_, rfl, rfl⟩
  apply hb_edge_mem hObj
  simp [buildHBEdges, hEmpty]

/-- Consecutive property HB edge. -/
lemma hb_consecutive (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj)
    (i : Nat) (hi : i + 1 < obj.props.length) :
    (buildGraph P).hasEdge
      (.property objIdx i) (.property objIdx (i + 1)) := by
  unfold DepGraph.hasEdge
  refine ⟨{ src := .property objIdx i, dst := .property objIdx (i + 1), kind := .happensBefore },
    ?_, rfl, rfl⟩
  apply hb_edge_mem hObj
  simp [buildHBEdges]
  cases h : obj.props.length with
  | zero => omega
  | succ n =>
    right; exact List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)

/-- The last-property-to-endInit HB edge exists. -/
lemma hb_last_endInit (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) (hNonempty : 0 < obj.props.length) :
    (buildGraph P).hasEdge
      (.property objIdx (obj.props.length - 1))
      (.endInit objIdx) := by
  unfold DepGraph.hasEdge
  refine ⟨{ src := .property objIdx (obj.props.length - 1), dst := .endInit objIdx, kind := .happensBefore },
    ?_, rfl, rfl⟩
  apply hb_edge_mem hObj
  simp [buildHBEdges]
  cases h : obj.props.length with
  | zero => omega
  | succ n =>
    right; apply List.mem_append_right; simp

end TAPL.StaticInit
