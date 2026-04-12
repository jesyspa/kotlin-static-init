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
  obtain ⟨hNE, obj, hObj, prop, hPropMem, acc, hAccMem, hAcc⟩ := hTrig
  apply mhb_edge_in_graph P o₁ obj hObj
  -- Show o₂ ∈ crossObjectDeps o₁ obj
  show o₂ ∈ (obj.crossAccesses o₁).map (·.2.1)
  simp only [ObjDecl.crossAccesses, List.mem_map, List.mem_flatMap, List.mem_filter]
  obtain ⟨propIdx, hIdx, hGet⟩ := List.mem_iff_getElem.mp hPropMem
  refine ⟨(propIdx, o₂, acc.2), ⟨(prop, propIdx), ?_, acc, ?_, ?_⟩, rfl⟩
  · exact List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_some_iff]; exact ⟨hIdx, hGet⟩)
  · exact ⟨hAccMem, by simp [hAcc, bne_iff_ne, hNE.symm]⟩
  · simp [hAcc]

/-- If `transitivelyTriggers P o₁ o₂`, there is a MixedPath from
    `(.endInit o₂)` to `(.qualifier o₁)`. -/
lemma transitive_trigger_path (P : Program) (hWF : P.WellFormed)
    (o₁ o₂ : Nat) (hTrig : transitivelyTriggers P o₁ o₂) :
    ∃ path, (buildGraph P).MixedPath (.endInit o₂) (.qualifier o₁) path := by
  induction hTrig with
  | single hDirect =>
    exact ⟨_, .cons _ _ _ _ (direct_trigger_mhb_edge P _ _ hDirect) (.nil _)⟩
  | trans hDirect _ ih =>
    obtain ⟨path_tail, hTail⟩ := ih
    -- Extract the intermediate object from WF
    obtain ⟨hNE, obj₁, hObj₁, prop₁, hProp₁, acc₁, hAcc₁, hEq₁⟩ := hDirect
    obtain ⟨obj_mid, hObj_mid, _⟩ :=
      hWF.accessesValid _ obj₁ hObj₁ prop₁ hProp₁ acc₁ hAcc₁
    rw [hEq₁] at hObj_mid
    -- Path: endInit o₃ →* qualifier o_mid →* endInit o_mid → qualifier o₁
    obtain ⟨path_mid, hMid⟩ := hb_path_qualifier_to_endInit P _ obj_mid hObj_mid
    have hEdge := direct_trigger_mhb_edge P _ _ ⟨hNE, obj₁, hObj₁, prop₁, hProp₁, acc₁, hAcc₁, hEq₁⟩
    exact ⟨_, hTail.append (hMid.append (.cons _ _ _ _ hEdge (.nil _)))⟩

/-- `transitivelyTriggers P o₁ o₂` implies `o₁` has a known object. -/
private lemma transitivelyTriggers_source_known {P : Program} {o₁ o₂ : Nat}
    (h : transitivelyTriggers P o₁ o₂) : ∃ obj, P[o₁]? = some obj := by
  cases h with
  | single hD => obtain ⟨_, obj, hObj, _⟩ := hD; exact ⟨obj, hObj⟩
  | trans hD _ => obtain ⟨_, obj, hObj, _⟩ := hD; exact ⟨obj, hObj⟩

/-- Graph mutual trigger cycle implies semantic mutual trigger. -/
lemma hasMutualTriggerCycle_to_hasMutualTrigger (P : Program) (_hWF : P.WellFormed)
    (o₁ o₂ : Nat) (h : (buildGraph P).hasMutualTriggerCycle o₁ o₂) :
    hasMutualTrigger P o₁ o₂ := by
  sorry

/-- Semantic mutual trigger implies graph mutual trigger cycle. -/
lemma hasMutualTrigger_to_hasMutualTriggerCycle (P : Program) (hWF : P.WellFormed)
    (o₁ o₂ : Nat) (h : hasMutualTrigger P o₁ o₂) :
    (buildGraph P).hasMutualTriggerCycle o₁ o₂ := by
  obtain ⟨hNE, hTrig₁₂, hTrig₂₁⟩ := h
  -- Get paths from transitive triggering
  obtain ⟨p₁₂, hp₁₂⟩ := transitive_trigger_path P hWF _ _ hTrig₁₂
  obtain ⟨p₂₁, hp₂₁⟩ := transitive_trigger_path P hWF _ _ hTrig₂₁
  -- Get HB paths within objects
  obtain ⟨obj₁, hObj₁⟩ := transitivelyTriggers_source_known hTrig₁₂
  obtain ⟨obj₂, hObj₂⟩ := transitivelyTriggers_source_known hTrig₂₁
  obtain ⟨q₁, hq₁⟩ := hb_path_qualifier_to_endInit P o₁ obj₁ hObj₁
  obtain ⟨q₂, hq₂⟩ := hb_path_qualifier_to_endInit P o₂ obj₂ hObj₂
  -- Build the cycle: qualifier o₁ →* endInit o₁ →* qualifier o₂ →* endInit o₂ →* qualifier o₁
  refine ⟨hNE, .qualifier o₁, .qualifier o₂, _, _, ?_, ?_,
    hq₁.append hp₂₁, hq₂.append hp₁₂⟩ <;> rfl

end TAPL.StaticInit
