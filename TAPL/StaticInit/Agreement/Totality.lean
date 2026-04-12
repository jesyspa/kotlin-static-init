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
  by_cases h : s.initState o = .uninitialized
  · cases hP : P[o]? with
    | none => exact ⟨_, TriggerInit.initUnknown s o h hP⟩
    | some obj =>
      -- Requires well-founded induction on uninitialised-object count
      sorry
  · exact ⟨s, TriggerInit.skip s o h⟩

/-- `EvalInit` is total. -/
theorem EvalInit_total (hWF : P.WellFormed) (s : State) (accs : List PropAccess) :
    ∃ s', EvalInit P s accs s' := by
  induction accs generalizing s with
  | nil => exact ⟨s, .nil s⟩
  | cons a rest ih =>
    obtain ⟨s_mid, h_trig⟩ := TriggerInit_total hWF s a.1
    obtain ⟨s_end, h_rest⟩ := ih s_mid
    exact ⟨s_end, .cons s a.1 a.2 rest s_mid s_end h_trig h_rest⟩

/-- `InitProps` is total. -/
theorem InitProps_total (hWF : P.WellFormed) (s : State) (o : Nat)
    (nextIdx : Nat) (props : List PropDecl) :
    ∃ s', InitProps P s o nextIdx props s' := by
  induction props generalizing s nextIdx with
  | nil => exact ⟨s, .nil s o nextIdx⟩
  | cons prop rest ih =>
    obtain ⟨s_mid, h_eval⟩ := EvalInit_total hWF s prop.init
    obtain ⟨s_end, h_rest⟩ := ih (s_mid.advanceInit o nextIdx) (nextIdx + 1)
    exact ⟨s_end, .cons s o nextIdx prop rest s_mid s_end h_eval h_rest⟩

end TAPL.StaticInit
