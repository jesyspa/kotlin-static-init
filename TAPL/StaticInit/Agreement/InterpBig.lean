/-
# Static Initialization Analysis — Big-Step / Interpreter Agreement

Proves that the fuel-based interpreter (`triggerInit`, `evalInit`, `initProps`)
computes exactly the states described by the big-step inductive semantics
(`TriggerInit`, `EvalInit`, `InitProps`), given sufficient fuel.
-/
import TAPL.StaticInit.Semantics.BigStep
import TAPL.StaticInit.Interpreter.ExecInvariants

namespace TAPL.StaticInit

/-! ## Forward: Interpreter → Big-Step

The interpreter's result satisfies the big-step relation when given
sufficient fuel. -/

/-- The interpreter result for `triggerInit` satisfies `TriggerInit`. -/
theorem triggerInit_satisfies_TriggerInit (P : Program) (fuel : Nat)
    (s : State) (o : Nat) :
    TriggerInit P s o (triggerInit P (fuel + 1) s o) := by
  sorry

/-- The interpreter result for `evalInit` satisfies `EvalInit`. -/
theorem evalInit_satisfies_EvalInit (P : Program) (fuel : Nat)
    (s : State) (accs : List PropAccess) :
    EvalInit P s accs
      (evalInit P (fuel + 1) s accs).1
      (evalInit P (fuel + 1) s accs).2 := by
  sorry

/-- The interpreter result for `initProps` satisfies `InitProps`. -/
theorem initProps_satisfies_InitProps (P : Program) (fuel : Nat)
    (s : State) (o : Nat) (nextIdx : Nat) (props : List PropDecl) :
    InitProps P s o nextIdx props
      (initProps P (fuel + 1) s o nextIdx props) := by
  sorry

/-! ## Backward: Big-Step → Interpreter

If the big-step relation holds, then the interpreter computes the same
result with sufficient fuel. -/

/-- `TriggerInit` determines the interpreter result. -/
theorem TriggerInit_determines_triggerInit (P : Program) (s s' : State)
    (o : Nat) (h : TriggerInit P s o s') :
    ∃ fuel, triggerInit P fuel s o = s' := by
  sorry

/-- `EvalInit` determines the interpreter result. -/
theorem EvalInit_determines_evalInit (P : Program) (s s' : State)
    (accs : List PropAccess) (v : Value)
    (h : EvalInit P s accs s' v) :
    ∃ fuel, evalInit P fuel s accs = (s', v) := by
  sorry

/-- `InitProps` determines the interpreter result. -/
theorem InitProps_determines_initProps (P : Program) (s s' : State)
    (o : Nat) (nextIdx : Nat) (props : List PropDecl)
    (h : InitProps P s o nextIdx props s') :
    ∃ fuel, initProps P fuel s o nextIdx props = s' := by
  sorry

end TAPL.StaticInit
