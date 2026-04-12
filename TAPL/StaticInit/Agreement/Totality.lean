/-
# Static Initialization Analysis — Totality

The big-step semantics (`TriggerInit`, `EvalInit`, `InitProps`) are total:
for every starting state, there exists a result state.
-/
import TAPL.StaticInit.Agreement.InterpBig

namespace TAPL.StaticInit

/-- `TriggerInit` is total: for any state and object, the trigger produces
    a result state. -/
theorem TriggerInit_total (hWF : P.WellFormed) (s : State) (o : Nat) :
    ∃ s', TriggerInit P s o s' := by
  exact ⟨_, triggerInit_satisfies_TriggerInit P P.length s o⟩

/-- `EvalInit` is total. -/
theorem EvalInit_total (hWF : P.WellFormed) (s : State) (accs : List PropAccess) :
    ∃ s', EvalInit P s accs s' := by
  exact ⟨_, evalInit_satisfies_EvalInit P P.length s accs⟩

/-- `InitProps` is total. -/
theorem InitProps_total (hWF : P.WellFormed) (s : State) (o : Nat)
    (nextIdx : Nat) (props : List PropDecl) :
    ∃ s', InitProps P s o nextIdx props s' := by
  exact ⟨_, initProps_satisfies_InitProps P P.length s o nextIdx props⟩

end TAPL.StaticInit
