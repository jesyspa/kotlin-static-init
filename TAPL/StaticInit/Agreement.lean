/-
# Static Initialization Analysis — Interpreter / Small-Step Agreement

Proves that the fuel-based interpreter (`triggerInit`, `evalInit`, `initProps`)
and the small-step operational semantics (`step`, `steps`) compute the same
final states, given sufficient fuel.
-/
import TAPL.StaticInit.ExecInvariants

namespace TAPL.StaticInit

/-! ## uninitCount — Fuel Sufficiency Measure -/

/-- The number of program-declared objects that are uninitialized in state `s`. -/
private def uninitCount (s : State) (P : Program) : Nat :=
  ((List.range P.length).filter (fun o => s.objState o == .uninitialized)).length

/-! ## Helper: Composing Step Sequences -/

/-- Composing: `(steps (m + n)).fst` = `steps n` from `(steps m).fst`. -/
lemma steps_add_fst (P : Program) (c : Config) (m n : Nat) :
    (steps P c (m + n)).1 = (steps P (steps P c m).1 n).1 := by
  induction m generalizing c with
  | zero => simp [steps]
  | succ m ih =>
    simp only [Nat.succ_add, steps]
    match hstep : step P c with
    | none =>
      symm
      cases n with
      | zero => simp [steps]
      | succ n => simp [steps, hstep]
    | some ⟨c', _evt⟩ =>
      exact ih c'

/-! ## Value Combining -/

/-- Combine two values: poison if either is poison, proper if both are proper. -/
private def combineVal (v₁ v₂ : Value) : Value :=
  match v₁, v₂ with
  | .poison, _ => .poison
  | _, .poison => .poison
  | .proper, .proper => .proper

/-! ## Forward Agreement: Fuel-Based → Small-Step -/

/-- Forward agreement for all three mutual functions. -/
private theorem forward_mutual (P : Program) (_hWF : P.WellFormed) (n : Nat) :
    -- (1) triggerInit at fuel n+1 agrees
    (∀ s o rest, uninitCount s P ≤ n →
      ∃ N, (steps P ⟨s, .trigger o :: rest⟩ N).1 =
        ⟨triggerInit P (n + 1) s o, rest⟩) ∧
    -- (2) evalAndWrite with accumulator at fuel n+1 agrees
    (∀ s ow pw accesses val nextIdx remaining rest, uninitCount s P ≤ n →
      ∃ N, (steps P ⟨s, .evalAndWrite ow pw accesses val nextIdx remaining :: rest⟩ N).1 =
        ⟨(evalInit P (n + 1) s accesses).1.writeProperty ow pw
           (combineVal val (evalInit P (n + 1) s accesses).2),
         .initObj ow nextIdx remaining :: rest⟩) ∧
    -- (3) initProps at fuel n+1 agrees
    (∀ s o nextIdx props rest, uninitCount s P ≤ n →
      ∃ N, (steps P ⟨s, .initObj o nextIdx props :: rest⟩ N).1 =
        ⟨(initProps P (n + 1) s o nextIdx props).setObjState o .initialized,
         rest⟩) := by
  sorry

/-- Forward: `triggerInit` at sufficient fuel reaches the same state as small-step. -/
theorem triggerInit_reaches_steps (P : Program) (hWF : P.WellFormed) :
    ∀ s o rest,
    ∃ N, (steps P ⟨s, .trigger o :: rest⟩ N).1 =
      ⟨triggerInit P (P.length) s o, rest⟩ := by
  sorry

/-- Backward: any small-step execution can be simulated by `triggerInit`
    at some fuel level. -/
theorem steps_reaches_triggerInit (P : Program) (hWF : P.WellFormed) :
    ∀ s o rest N,
    ∃ fuel, (steps P ⟨s, .trigger o :: rest⟩ N).1.state =
      triggerInit P fuel s o := by
  sorry

end TAPL.StaticInit
