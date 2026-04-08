/-
# Static Initialization Analysis — Graph Edge Membership

Lemmas establishing that edges produced by `buildGraph` are present in the
dependency graph: access edges, may-happen-before edges, and happens-before
edges (qualifier→first, consecutive, last→endInit).
-/
import TAPL.StaticInit.Construction

namespace TAPL.StaticInit

/-! ## Graph Edge Membership -/

/-- An access edge is in `buildGraph P` if the corresponding property access
    exists in the program. -/
lemma access_edge_in_graph (P : Program) (obj : ObjDecl) (hObj : obj ∈ P)
    (prop : PropDecl) (hProp : prop ∈ obj.props)
    (o' : ObjName) (q : PropName) (hAcc : (o', q) ∈ prop.init) :
    (buildGraph P).hasEdge (.property o' q) (.property obj.name prop.name) := by
  refine ⟨⟨_, _, .access⟩, ?_, rfl, rfl⟩
  simp [buildGraph, List.mem_append, List.mem_flatMap]
  right; left; exact ⟨obj, hObj, by
    simp [buildAccessEdges, List.mem_flatMap, List.mem_map]
    exact ⟨prop, hProp, hAcc, rfl⟩⟩

/-- A may-happen-before edge is in `buildGraph P` if the corresponding
    cross-object dependency exists. -/
lemma mhb_edge_in_graph (P : Program) (obj : ObjDecl) (hObj : obj ∈ P)
    (o' : ObjName) (hDep : o' ∈ crossObjectDeps obj) :
    (buildGraph P).hasEdge (.endInit o') (.qualifier obj.name) := by
  refine ⟨⟨_, _, .mayHappenBefore⟩, ?_, rfl, rfl⟩
  simp [buildGraph, List.mem_append, List.mem_flatMap]
  right; right; exact ⟨obj, hObj, by
    simp [buildMHBEdges, List.mem_map]; exact hDep⟩

private lemma hb_edge_mem {P : Program} {obj : ObjDecl}
    (hObj : obj ∈ P) {e : Edge} (hE : e ∈ buildHBEdges obj) :
    e ∈ (buildGraph P).edges := by
  simp [buildGraph, List.mem_append, List.mem_flatMap]
  left; exact ⟨obj, hObj, hE⟩

/-- The qualifier-to-first-property HB edge exists. -/
lemma hb_qualifier_first (P : Program) (obj : ObjDecl) (hObj : obj ∈ P)
    (p : PropDecl) (ps : List PropDecl) (hProps : obj.props = p :: ps) :
    (buildGraph P).hasEdge (.qualifier obj.name) (.property obj.name p.name) := by
  let e : Edge := ⟨.qualifier obj.name, .property obj.name p.name, .happensBefore⟩
  exact ⟨e, hb_edge_mem hObj (by simp [buildHBEdges, hProps, e]), rfl, rfl⟩

/-- The qualifier-to-endInit HB edge exists when the object has no properties. -/
lemma hb_qualifier_endInit_empty (P : Program) (obj : ObjDecl) (hObj : obj ∈ P)
    (hEmpty : obj.props = []) :
    (buildGraph P).hasEdge (.qualifier obj.name) (.endInit obj.name) := by
  let e : Edge := ⟨.qualifier obj.name, .endInit obj.name, .happensBefore⟩
  exact ⟨e, hb_edge_mem hObj (by simp [buildHBEdges, hEmpty, e]), rfl, rfl⟩

/-- Consecutive property HB edge. -/
lemma hb_consecutive (P : Program) (obj : ObjDecl) (hObj : obj ∈ P)
    (p : PropDecl) (ps : List PropDecl) (hProps : obj.props = p :: ps)
    (a b : PropDecl) (hConsec : (a, b) ∈ (p :: ps).zip ps) :
    (buildGraph P).hasEdge
      (.property obj.name a.name) (.property obj.name b.name) := by
  let e : Edge := ⟨.property obj.name a.name, .property obj.name b.name, .happensBefore⟩
  exact ⟨e, hb_edge_mem hObj (by simp [buildHBEdges, hProps, e]; exact ⟨a, b, hConsec, rfl, rfl⟩),
         rfl, rfl⟩

/-- The last-property-to-endInit HB edge exists. -/
lemma hb_last_endInit (P : Program) (obj : ObjDecl) (hObj : obj ∈ P)
    (p : PropDecl) (ps : List PropDecl) (hProps : obj.props = p :: ps) :
    (buildGraph P).hasEdge
      (.property obj.name ((p :: ps).getLast (by simp)).name)
      (.endInit obj.name) := by
  let e : Edge := ⟨.property obj.name ((p :: ps).getLast (by simp)).name,
                   .endInit obj.name, .happensBefore⟩
  exact ⟨e, hb_edge_mem hObj (by simp [buildHBEdges, hProps, e]), rfl, rfl⟩

end TAPL.StaticInit
