/-
# Static Initialization Analysis — Small-Step / Big-Step Agreement

Proves that the small-step operational semantics (`Step`, `Steps`) and the
big-step inductive semantics (`TriggerInit`, `EvalInit`, `InitProps`) describe
the same state transitions.
-/
import TAPL.StaticInit.Semantics.BigStep

namespace TAPL.StaticInit

/-! ## Forward: Big-Step → Small-Step -/

/-- If `TriggerInit P s o s'`, then starting from `⟨s, .trigger o :: rest⟩`,
    a sequence of small steps reaches `⟨s', rest⟩`. -/
theorem TriggerInit_to_Steps (P : Program) (s s' : State) (o : Nat)
    (rest : List Frame)
    (h : TriggerInit P s o s') :
    Steps P ⟨s, .trigger o :: rest⟩ ⟨s', rest⟩ := by
  sorry

/-- If `EvalInit P s accs s' v`, then starting from the appropriate
    `evalAndWrite` frame, a sequence of small steps reaches the write
    and continues to `initObj`. -/
theorem EvalInit_to_Steps (P : Program) (s s' : State)
    (accs : List PropAccess) (v : Value)
    (o : Nat) (p : Nat) (acc : Value)
    (nextIdx : Nat) (remaining : List PropDecl) (rest : List Frame)
    (h : EvalInit P s accs s' v) :
    Steps P ⟨s, .evalAndWrite o p accs acc nextIdx remaining :: rest⟩
      ⟨s'.writeProperty o p (acc.combine v),
       .initObj o nextIdx remaining :: rest⟩ := by
  sorry

/-- If `InitProps P s o nextIdx props s'`, then starting from the
    `initObj` frame, a sequence of small steps reaches `⟨s', rest⟩`
    with object `o` marked as initialized. -/
theorem InitProps_to_Steps (P : Program) (s s' : State)
    (o : Nat) (nextIdx : Nat) (props : List PropDecl) (rest : List Frame)
    (h : InitProps P s o nextIdx props s') :
    Steps P ⟨s, .initObj o nextIdx props :: rest⟩
      ⟨s'.setObjState o .initialized, rest⟩ := by
  sorry

/-! ## Backward: Small-Step → Big-Step -/

/-- If a sequence of small steps from a trigger frame completes
    (consuming the frame), the resulting state satisfies `TriggerInit`. -/
theorem Steps_to_TriggerInit (P : Program) (hWF : P.WellFormed)
    (s s' : State) (o : Nat) (rest : List Frame)
    (h : Steps P ⟨s, .trigger o :: rest⟩ ⟨s', rest⟩) :
    TriggerInit P s o s' := by
  sorry

end TAPL.StaticInit
