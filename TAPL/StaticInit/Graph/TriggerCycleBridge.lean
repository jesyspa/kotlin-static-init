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
  sorry

/-- If `transitivelyTriggers P o₁ o₂`, there is a MixedPath from
    `(.endInit o₂)` to `(.qualifier o₁)`. -/
lemma transitive_trigger_path (P : Program) (hWF : P.WellFormed)
    (o₁ o₂ : Nat) (hTrig : transitivelyTriggers P o₁ o₂) :
    ∃ path, (buildGraph P).MixedPath (.endInit o₂) (.qualifier o₁) path := by
  sorry

/-- Graph mutual trigger cycle implies semantic mutual trigger. -/
lemma hasMutualTriggerCycle_to_hasMutualTrigger (P : Program) (_hWF : P.WellFormed)
    (o₁ o₂ : Nat) (h : (buildGraph P).hasMutualTriggerCycle o₁ o₂) :
    hasMutualTrigger P o₁ o₂ := by
  sorry

/-- Semantic mutual trigger implies graph mutual trigger cycle. -/
lemma hasMutualTrigger_to_hasMutualTriggerCycle (P : Program) (hWF : P.WellFormed)
    (o₁ o₂ : Nat) (h : hasMutualTrigger P o₁ o₂) :
    (buildGraph P).hasMutualTriggerCycle o₁ o₂ := by
  sorry

end TAPL.StaticInit
