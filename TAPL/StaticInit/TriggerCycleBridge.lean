/-
# Static Initialization Analysis — Trigger Cycle Bridge

Cross-entity edge analysis, `transitivelyTriggers` extraction from
mixed paths, and the `hasMutualTriggerCycle ↔ hasMutualTrigger` equivalence.

Note: these results characterize a necessary condition for deadlock under
concurrent lazy initialization, but the current formalization has no
concurrency model.  See `Graph.lean` for discussion.
-/
import TAPL.StaticInit.GraphMembership
import TAPL.StaticInit.PathLemmas

namespace TAPL.StaticInit

/-! ## Cross-Entity Edge Helpers -/

-- Extract that the source object of a transitivelyTriggers exists in the program
private lemma obj_of_transitivelyTriggers_source (P : Program)
    (o₁ o₂ : ObjName) (h : transitivelyTriggers P o₁ o₂) :
    ∃ obj ∈ P, obj.name = o₁ := by
  cases h with
  | single h => obtain ⟨_, obj, hObj, hName, _⟩ := h; exact ⟨obj, hObj, hName⟩
  | trans h _ => obtain ⟨_, obj, hObj, hName, _⟩ := h; exact ⟨obj, hObj, hName⟩

-- Transitivity of transitivelyTriggers
lemma transitivelyTriggers_append {P : Program} {o₁ o₂ o₃ : ObjName}
    (h₁ : transitivelyTriggers P o₁ o₂) (h₂ : transitivelyTriggers P o₂ o₃) :
    transitivelyTriggers P o₁ o₃ := by
  induction h₁ with
  | single h => exact .trans h h₂
  | trans h _ ih => exact .trans h (ih h₂)

-- HB edges have the same enclosing entity
private lemma hb_edge_same_enclosing {obj : ObjDecl} {e : Edge}
    (he : e ∈ buildHBEdges obj) :
    e.src.enclosing = obj.name ∧ e.dst.enclosing = obj.name := by
  cases hProps : obj.props with
  | nil =>
    simp [buildHBEdges, hProps] at he; subst he; exact ⟨rfl, rfl⟩
  | cons p ps =>
    simp only [buildHBEdges, hProps, List.mem_append, List.mem_singleton,
      List.mem_map, Prod.exists] at he
    rcases he with (rfl | ⟨a, b, _, rfl⟩) | rfl <;> simp [Node.enclosing]

-- Cross-entity edges in buildGraph imply directlyTriggers
private lemma cross_entity_edge_directlyTriggers (P : Program)
    (u v : Node) (hEdge : (buildGraph P).hasEdge u v)
    (hCross : u.enclosing ≠ v.enclosing) :
    directlyTriggers P v.enclosing u.enclosing := by
  obtain ⟨e, he, hSrc, hDst⟩ := hEdge
  simp only [buildGraph, List.mem_append] at he
  rcases he with (he | he) | he
  · -- HB edge: same entity, contradiction
    obtain ⟨obj, _, hHB⟩ := List.mem_flatMap.mp he
    have ⟨hsrc, hdst⟩ := hb_edge_same_enclosing hHB
    subst hSrc; subst hDst
    exact absurd (hsrc.trans hdst.symm) hCross
  · -- Access edge: extract directlyTriggers
    obtain ⟨obj, hObj, hAcc⟩ := List.mem_flatMap.mp he
    unfold buildAccessEdges at hAcc
    obtain ⟨prop, hProp, hMap⟩ := List.mem_flatMap.mp hAcc
    obtain ⟨⟨tgtObj, tgtProp⟩, hAccMem, rfl⟩ := List.mem_map.mp hMap
    subst hSrc; subst hDst
    simp only [Node.enclosing] at hCross ⊢
    exact ⟨hCross.symm, obj, hObj, rfl, prop, hProp, (tgtObj, tgtProp), hAccMem, rfl⟩
  · -- MHB edge: extract directlyTriggers from crossObjectDeps
    obtain ⟨obj, hObj, hMHB⟩ := List.mem_flatMap.mp he
    unfold buildMHBEdges at hMHB
    obtain ⟨dep, hDep, rfl⟩ := List.mem_map.mp hMHB
    subst hSrc; subst hDst
    simp only [Node.enclosing] at hCross ⊢
    -- Extract access info from crossObjectDeps
    unfold crossObjectDeps at hDep
    obtain ⟨ca, hCA, rfl⟩ := List.mem_map.mp hDep
    unfold ObjDecl.crossAccesses at hCA
    obtain ⟨prop, hProp, hFiltered⟩ := List.mem_flatMap.mp hCA
    obtain ⟨acc, hAcc', rfl⟩ := List.mem_map.mp hFiltered
    have ⟨hAccMem, hPred⟩ := List.mem_filter.mp hAcc'
    have hNeq : acc.fst ≠ obj.name := by simpa [bne_iff_ne] using hPred
    exact ⟨hNeq.symm, obj, hObj, rfl, prop, hProp, acc, hAccMem, rfl⟩

-- A cross-entity MixedPath implies transitivelyTriggers (reversed)
private lemma path_implies_triggers (P : Program)
    (u v : Node) (path : List Node)
    (hPath : (buildGraph P).MixedPath u v path)
    (hCross : u.enclosing ≠ v.enclosing) :
    transitivelyTriggers P v.enclosing u.enclosing := by
  induction hPath with
  | nil => exact absurd rfl hCross
  | cons a b c _ hEdge _ ih =>
    by_cases hab : a.enclosing = b.enclosing
    · -- Same entity: the cross happens later
      rw [show a.enclosing = b.enclosing from hab]
      exact ih (hab ▸ hCross)
    · -- Cross-entity edge a → b
      have hDT := cross_entity_edge_directlyTriggers P a b hEdge hab
      by_cases hbc : b.enclosing = c.enclosing
      · rw [show c.enclosing = b.enclosing from hbc.symm]; exact .single hDT
      · exact transitivelyTriggers_append (ih hbc) (.single hDT)

/-! ## Trigger Cycle Bridge Lemmas -/

/-- If `directlyTriggers P o₁ o₂`, there is a MHB edge from
    `(.endInit o₂)` to `(.qualifier o₁)` in `buildGraph P`. -/
lemma direct_trigger_mhb_edge (P : Program) (o₁ o₂ : ObjName)
    (hTrig : directlyTriggers P o₁ o₂) :
    (buildGraph P).hasEdge (.endInit o₂) (.qualifier o₁) := by
  obtain ⟨hne, obj, hObj, hName, prop, hProp, acc, hAcc, hAccName⟩ := hTrig
  rw [← hName]
  apply mhb_edge_in_graph P obj hObj o₂
  -- Need: o₂ ∈ crossObjectDeps obj
  simp only [crossObjectDeps, ObjDecl.crossAccesses, List.mem_map, List.mem_flatMap,
    List.mem_filter]
  refine ⟨(prop.name, acc.1, acc.2), ⟨prop, hProp, acc, ⟨hAcc, ?_⟩, rfl⟩, hAccName⟩
  simp [hAccName, hName]; exact hne.symm

/-- If `transitivelyTriggers P o₁ o₂`, there is a MixedPath from
    `(.endInit o₂)` to `(.qualifier o₁)`. -/
lemma transitive_trigger_path (P : Program) (hWF : P.WellFormed)
    (o₁ o₂ : ObjName) (hTrig : transitivelyTriggers P o₁ o₂) :
    ∃ path, (buildGraph P).MixedPath (.endInit o₂) (.qualifier o₁) path := by
  induction hTrig with
  | single h =>
    exact ⟨[_], .cons _ _ _ _ (direct_trigger_mhb_edge P _ _ h) (.nil _)⟩
  | trans hDirect _hTrans ih =>
    obtain ⟨pathTail, hPathTail⟩ := ih
    -- Get edge from hDirect: endInit o₂✝ → qualifier o₁✝
    have hEdge := direct_trigger_mhb_edge P _ _ hDirect
    -- Get target object for the intermediate node
    obtain ⟨_, obj₁, hObj₁, _, prop₁, hProp₁, acc₁, hAcc₁, hAccName₁⟩ := hDirect
    obtain ⟨tgt, hTgt, hTgtName, _⟩ := hWF.accessesValid obj₁ hObj₁ prop₁ hProp₁ acc₁ hAcc₁
    -- HB path: qualifier o₂✝ →* endInit o₂✝
    have hName₂ := hTgtName ▸ hAccName₁ -- tgt.name = o₂✝
    obtain ⟨hbPath, hHBPath⟩ := hb_path_qualifier_to_endInit P tgt hTgt
    rw [← hName₂] at hPathTail hEdge
    exact ⟨_, (hPathTail.append hHBPath).append
      (.cons _ _ _ _ hEdge (.nil _))⟩

/-- Graph mutual trigger cycle implies semantic mutual trigger. -/
lemma hasMutualTriggerCycle_to_hasMutualTrigger (P : Program) (_hWF : P.WellFormed)
    (o₁ o₂ : ObjName) (h : (buildGraph P).hasMutualTriggerCycle o₁ o₂) :
    hasMutualTrigger P o₁ o₂ := by
  obtain ⟨hne, u, v, p₁, p₂, hu, hv, hPath₁, hPath₂⟩ := h
  refine ⟨hne, ?_, ?_⟩
  · rw [← hu, ← hv]
    exact path_implies_triggers P v u p₂ hPath₂ (by rw [hv, hu]; exact hne.symm)
  · rw [← hv, ← hu]
    exact path_implies_triggers P u v p₁ hPath₁ (by rw [hu, hv]; exact hne)

/-- Semantic mutual trigger implies graph mutual trigger cycle. -/
lemma hasMutualTrigger_to_hasMutualTriggerCycle (P : Program) (hWF : P.WellFormed)
    (o₁ o₂ : ObjName) (h : hasMutualTrigger P o₁ o₂) :
    (buildGraph P).hasMutualTriggerCycle o₁ o₂ := by
  obtain ⟨hne, hTrig₁₂, hTrig₂₁⟩ := h
  obtain ⟨path₁, hPath₁⟩ := transitive_trigger_path P hWF o₁ o₂ hTrig₁₂
  obtain ⟨path₂, hPath₂⟩ := transitive_trigger_path P hWF o₂ o₁ hTrig₂₁
  -- Get objects for o₁ and o₂
  obtain ⟨obj₁, hObj₁, hName₁⟩ := obj_of_transitivelyTriggers_source P o₁ o₂ hTrig₁₂
  obtain ⟨obj₂, hObj₂, hName₂⟩ := obj_of_transitivelyTriggers_source P o₂ o₁ hTrig₂₁
  -- HB paths within each object
  obtain ⟨hbP1, hHBP1⟩ := hb_path_qualifier_to_endInit P obj₁ hObj₁
  obtain ⟨hbP2, hHBP2⟩ := hb_path_qualifier_to_endInit P obj₂ hObj₂
  rw [hName₁] at hHBP1
  rw [hName₂] at hHBP2
  exact ⟨hne, .qualifier o₁, .qualifier o₂, _, _,
    rfl, rfl, hHBP1.append hPath₂, hHBP2.append hPath₁⟩

end TAPL.StaticInit
