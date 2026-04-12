/-
# Static Initialization Analysis — Trigger Cycle Bridge

Cross-entity edge analysis, `transitivelyTriggers` extraction from
mixed paths, and the `hasMutualTriggerCycle ↔ hasMutualTrigger` equivalence.

Note: these results characterize a necessary condition for deadlock under
concurrent lazy initialization, but the current formalization has no
concurrency model.  See `Graph/Graph.lean` for discussion.
-/
import TAPL.StaticInit.Graph.Membership
import TAPL.StaticInit.Graph.PathLemmas

namespace TAPL.StaticInit

/-! ## Cross-Entity Edge Helpers -/

-- Transitivity of transitivelyTriggers
lemma transitivelyTriggers_append {P : Program} {o₁ o₂ o₃ : Nat}
    (h₁ : transitivelyTriggers P o₁ o₂) (h₂ : transitivelyTriggers P o₂ o₃) :
    transitivelyTriggers P o₁ o₃ := by
  induction h₁ with
  | single h => exact .trans h h₂
  | trans h _ ih => exact .trans h (ih h₂)

/-- If `directlyTriggers P o₁ o₂`, there is a MHB edge from
    `(.endInit o₂)` to `(.qualifier o₁)` in `buildGraph P`. -/
lemma direct_trigger_mhb_edge (P : Program) (o₁ o₂ : Nat)
    (hTrig : directlyTriggers P o₁ o₂) :
    (buildGraph P).hasEdge (.endInit o₂) (.qualifier o₁) := by
  unfold directlyTriggers at hTrig
  obtain ⟨hne, obj, hObj, prop, hProp, acc, hAcc, hAccObj⟩ := hTrig
  apply mhb_edge_in_graph P o₁ obj hObj o₂
  obtain ⟨propIdx, hPropIdx⟩ := List.mem_iff_getElem?.mp hProp
  rw [crossObjectDeps, List.mem_map]
  refine ⟨(propIdx, acc.1, acc.2), ?_, hAccObj⟩
  rw [ObjDecl.crossAccesses, List.mem_flatMap]
  refine ⟨(prop, propIdx), List.mk_mem_zipIdx_iff_getElem?.mpr hPropIdx, ?_⟩
  rw [List.mem_map]
  refine ⟨acc, ?_, rfl⟩
  rw [List.mem_filter]
  constructor
  · exact hAcc
  · rw [bne_iff_ne, hAccObj]; exact hne.symm

/-- If `transitivelyTriggers P o₁ o₂`, there is a MixedPath from
    `(.endInit o₂)` to `(.qualifier o₁)`. -/
lemma transitive_trigger_path (P : Program) (hWF : P.WellFormed)
    (o₁ o₂ : Nat) (hTrig : transitivelyTriggers P o₁ o₂) :
    ∃ path, (buildGraph P).MixedPath (.endInit o₂) (.qualifier o₁) path := by
  induction hTrig with
  | single h =>
    exact ⟨[_], .cons _ _ _ _ (direct_trigger_mhb_edge P _ _ h) (.nil _)⟩
  | trans h₁ _ ih =>
    obtain ⟨path_ih, hPath_ih⟩ := ih
    -- Extract target object from WellFormed
    have hEdge := direct_trigger_mhb_edge P _ _ h₁
    unfold directlyTriggers at h₁
    obtain ⟨_, obj₁, hObj₁, prop, hPropMem, acc, hAccMem, hAccObj⟩ := h₁
    obtain ⟨objM, hObjM, _⟩ := hWF.accessesValid _ _ hObj₁ _ hPropMem _ hAccMem
    rw [hAccObj] at hObjM
    obtain ⟨path_hb, hPath_hb⟩ := hb_path_qualifier_to_endInit P _ objM hObjM
    exact ⟨path_ih ++ path_hb ++ [_],
      (hPath_ih.append hPath_hb).append (.cons _ _ _ _ hEdge (.nil _))⟩

private lemma transitivelyTriggers_source {P : Program} {o₁ o₂ : Nat}
    (h : transitivelyTriggers P o₁ o₂) :
    ∃ obj, P[o₁]? = some obj := by
  cases h with
  | single h =>
    simp only [directlyTriggers] at h
    obtain ⟨_, obj, hObj, _⟩ := h; exact ⟨obj, hObj⟩
  | trans h _ =>
    simp only [directlyTriggers] at h
    obtain ⟨_, obj, hObj, _⟩ := h; exact ⟨obj, hObj⟩

/-- Graph mutual trigger cycle implies semantic mutual trigger. -/
lemma hasMutualTriggerCycle_to_hasMutualTrigger (P : Program) (_hWF : P.WellFormed)
    (o₁ o₂ : Nat) (h : (buildGraph P).hasMutualTriggerCycle o₁ o₂) :
    hasMutualTrigger P o₁ o₂ := by
  sorry

/-- Semantic mutual trigger implies graph mutual trigger cycle. -/
lemma hasMutualTrigger_to_hasMutualTriggerCycle (P : Program) (hWF : P.WellFormed)
    (o₁ o₂ : Nat) (h : hasMutualTrigger P o₁ o₂) :
    (buildGraph P).hasMutualTriggerCycle o₁ o₂ := by
  simp only [hasMutualTrigger] at h
  obtain ⟨hne, hTrig₁₂, hTrig₂₁⟩ := h
  obtain ⟨path₁₂, hPath₁₂⟩ := transitive_trigger_path P hWF _ _ hTrig₁₂
  obtain ⟨path₂₁, hPath₂₁⟩ := transitive_trigger_path P hWF _ _ hTrig₂₁
  obtain ⟨obj₁, hObj₁⟩ := transitivelyTriggers_source hTrig₁₂
  obtain ⟨obj₂, hObj₂⟩ := transitivelyTriggers_source hTrig₂₁
  obtain ⟨path_hb₁, hPath_hb₁⟩ := hb_path_qualifier_to_endInit P o₁ obj₁ hObj₁
  obtain ⟨path_hb₂, hPath_hb₂⟩ := hb_path_qualifier_to_endInit P o₂ obj₂ hObj₂
  simp only [DepGraph.hasMutualTriggerCycle]
  exact ⟨hne, .qualifier o₁, .qualifier o₂,
    path_hb₁ ++ path₂₁, path_hb₂ ++ path₁₂,
    rfl, rfl,
    hPath_hb₁.append hPath₂₁, hPath_hb₂.append hPath₁₂⟩

end TAPL.StaticInit
