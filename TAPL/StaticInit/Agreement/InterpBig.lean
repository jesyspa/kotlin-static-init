/-
# Static Initialization Analysis — Big-Step / Interpreter Agreement

Proves that the fuel-based interpreter (`triggerInit`, `evalInit`, `initProps`)
computes exactly the states described by the big-step inductive semantics
(`TriggerInit`, `EvalInit`, `InitProps`), given sufficient fuel.
-/
import TAPL.StaticInit.Semantics.BigStep
import TAPL.StaticInit.Interpreter.ExecInvariants

namespace TAPL.StaticInit

/-! ## Reduction Lemmas for the Interpreter -/

private lemma triggerInit_uninit_some (P : Program) (fuel : Nat) (s : State)
    (o : Nat) (obj : ObjDecl) (hUninit : s.initState o = .uninitialized)
    (hFind : P[o]? = some obj) :
    triggerInit P (fuel + 1) s o =
      (initProps P fuel (s.beginInit o) o 0 obj.props).finishInit o := by
  simp [triggerInit, triggerInitT, hUninit, hFind, initProps]

private lemma triggerInit_uninit_none (P : Program) (fuel : Nat) (s : State)
    (o : Nat) (hUninit : s.initState o = .uninitialized) (hFind : P[o]? = none) :
    triggerInit P (fuel + 1) s o = (s.beginInit o).finishInit o := by
  simp [triggerInit, triggerInitT, hUninit, hFind]

/-! ## Big-Step → Interpreter Agreement

If the big-step relation holds, the interpreter computes the same result with
sufficient fuel. We prove a strengthened version: ∃ fuel such that all
fuel' ≥ fuel give the same result. This lets us combine fuels via `max`.

The proofs use the combined recursor `TriggerInit.rec` / `EvalInit.rec` /
`InitProps.rec` because Lean's `induction` tactic does not support mutual
inductives. -/

/-- `TriggerInit` determines the interpreter result (with fuel monotonicity). -/
theorem TriggerInit_determines_triggerInit (P : Program) (s s' : State)
    (o : Nat) (h : TriggerInit P s o s') :
    ∃ fuel, ∀ fuel', fuel ≤ fuel' → triggerInit P fuel' s o = s' :=
  TriggerInit.rec
    (motive_1 := fun s o s' _ =>
      ∃ fuel, ∀ fuel', fuel ≤ fuel' → triggerInit P fuel' s o = s')
    (motive_2 := fun s o nextIdx props s' _ =>
      ∃ fuel, ∀ fuel', fuel ≤ fuel' → initProps P fuel' s o nextIdx props = s')
    (motive_3 := fun s accs s' _ =>
      ∃ fuel, ∀ fuel', fuel ≤ fuel' → evalInit P fuel' s accs = s')
    -- skip
    (fun s o hNotUninit => ⟨1, fun fuel' hle => by
      have : fuel' = (fuel' - 1) + 1 := by omega
      rw [this]; exact triggerInit_not_uninit P _ s o hNotUninit⟩)
    -- initKnown
    (fun s o obj s_after hUninit hFind _hProps ih =>
      ih.elim fun fuelP hfuelP =>
        ⟨fuelP + 1, fun fuel' hle => by
          have : fuel' = (fuel' - 1) + 1 := by omega
          rw [this, triggerInit_uninit_some P _ s o obj hUninit hFind,
              hfuelP (fuel' - 1) (by omega)]⟩)
    -- initUnknown
    (fun s o hUninit hFind => ⟨1, fun fuel' hle => by
      have : fuel' = (fuel' - 1) + 1 := by omega
      rw [this]; exact triggerInit_uninit_none P _ s o hUninit hFind⟩)
    -- InitProps.nil
    (fun s _o _nextIdx => ⟨0, fun _ _ => by simp [initProps, initPropsT]⟩)
    -- InitProps.cons
    (fun s o nextIdx prop remaining s_mid s_end _hEval _hRest ih_eval ih_rest =>
      ih_eval.elim fun fuel₁ hfuel₁ =>
        ih_rest.elim fun fuel₂ hfuel₂ =>
          ⟨max fuel₁ fuel₂, fun fuel' hle => by
            rw [initProps_cons_eq,
                hfuel₁ fuel' (by omega)]
            exact hfuel₂ fuel' (by omega)⟩)
    -- EvalInit.nil
    (fun s => ⟨0, fun _ _ => by simp [evalInit, evalInitT]⟩)
    -- EvalInit.cons
    (fun s o p rest s_mid s_end _hTrigger _hRest ih_trigger ih_rest =>
      ih_trigger.elim fun fuel₁ hfuel₁ =>
        ih_rest.elim fun fuel₂ hfuel₂ =>
          ⟨max fuel₁ fuel₂, fun fuel' hle => by
            rw [evalInit_cons_eq,
                hfuel₁ fuel' (by omega)]
            exact hfuel₂ fuel' (by omega)⟩)
    h

/-- `EvalInit` determines the interpreter result (with fuel monotonicity). -/
theorem EvalInit_determines_evalInit (P : Program) (s s' : State)
    (accs : List PropAccess) (h : EvalInit P s accs s') :
    ∃ fuel, ∀ fuel', fuel ≤ fuel' → evalInit P fuel' s accs = s' :=
  EvalInit.rec
    (motive_1 := fun s o s' _ =>
      ∃ fuel, ∀ fuel', fuel ≤ fuel' → triggerInit P fuel' s o = s')
    (motive_2 := fun s o nextIdx props s' _ =>
      ∃ fuel, ∀ fuel', fuel ≤ fuel' → initProps P fuel' s o nextIdx props = s')
    (motive_3 := fun s accs s' _ =>
      ∃ fuel, ∀ fuel', fuel ≤ fuel' → evalInit P fuel' s accs = s')
    (fun s o hNotUninit => ⟨1, fun fuel' hle => by
      have : fuel' = (fuel' - 1) + 1 := by omega
      rw [this]; exact triggerInit_not_uninit P _ s o hNotUninit⟩)
    (fun s o obj s_after hUninit hFind _hProps ih =>
      ih.elim fun fuelP hfuelP =>
        ⟨fuelP + 1, fun fuel' hle => by
          have : fuel' = (fuel' - 1) + 1 := by omega
          rw [this, triggerInit_uninit_some P _ s o obj hUninit hFind,
              hfuelP (fuel' - 1) (by omega)]⟩)
    (fun s o hUninit hFind => ⟨1, fun fuel' hle => by
      have : fuel' = (fuel' - 1) + 1 := by omega
      rw [this]; exact triggerInit_uninit_none P _ s o hUninit hFind⟩)
    (fun s _o _nextIdx => ⟨0, fun _ _ => by simp [initProps, initPropsT]⟩)
    (fun s o nextIdx prop remaining s_mid s_end _hEval _hRest ih_eval ih_rest =>
      ih_eval.elim fun fuel₁ hfuel₁ =>
        ih_rest.elim fun fuel₂ hfuel₂ =>
          ⟨max fuel₁ fuel₂, fun fuel' hle => by
            rw [initProps_cons_eq,
                hfuel₁ fuel' (by omega)]
            exact hfuel₂ fuel' (by omega)⟩)
    (fun s => ⟨0, fun _ _ => by simp [evalInit, evalInitT]⟩)
    (fun s o p rest s_mid s_end _hTrigger _hRest ih_trigger ih_rest =>
      ih_trigger.elim fun fuel₁ hfuel₁ =>
        ih_rest.elim fun fuel₂ hfuel₂ =>
          ⟨max fuel₁ fuel₂, fun fuel' hle => by
            rw [evalInit_cons_eq,
                hfuel₁ fuel' (by omega)]
            exact hfuel₂ fuel' (by omega)⟩)
    h

/-- `InitProps` determines the interpreter result (with fuel monotonicity). -/
theorem InitProps_determines_initProps (P : Program) (s s' : State)
    (o : Nat) (nextIdx : Nat) (props : List PropDecl)
    (h : InitProps P s o nextIdx props s') :
    ∃ fuel, ∀ fuel', fuel ≤ fuel' → initProps P fuel' s o nextIdx props = s' :=
  InitProps.rec
    (motive_1 := fun s o s' _ =>
      ∃ fuel, ∀ fuel', fuel ≤ fuel' → triggerInit P fuel' s o = s')
    (motive_2 := fun s o nextIdx props s' _ =>
      ∃ fuel, ∀ fuel', fuel ≤ fuel' → initProps P fuel' s o nextIdx props = s')
    (motive_3 := fun s accs s' _ =>
      ∃ fuel, ∀ fuel', fuel ≤ fuel' → evalInit P fuel' s accs = s')
    (fun s o hNotUninit => ⟨1, fun fuel' hle => by
      have : fuel' = (fuel' - 1) + 1 := by omega
      rw [this]; exact triggerInit_not_uninit P _ s o hNotUninit⟩)
    (fun s o obj s_after hUninit hFind _hProps ih =>
      ih.elim fun fuelP hfuelP =>
        ⟨fuelP + 1, fun fuel' hle => by
          have : fuel' = (fuel' - 1) + 1 := by omega
          rw [this, triggerInit_uninit_some P _ s o obj hUninit hFind,
              hfuelP (fuel' - 1) (by omega)]⟩)
    (fun s o hUninit hFind => ⟨1, fun fuel' hle => by
      have : fuel' = (fuel' - 1) + 1 := by omega
      rw [this]; exact triggerInit_uninit_none P _ s o hUninit hFind⟩)
    (fun s _o _nextIdx => ⟨0, fun _ _ => by simp [initProps, initPropsT]⟩)
    (fun s o nextIdx prop remaining s_mid s_end _hEval _hRest ih_eval ih_rest =>
      ih_eval.elim fun fuel₁ hfuel₁ =>
        ih_rest.elim fun fuel₂ hfuel₂ =>
          ⟨max fuel₁ fuel₂, fun fuel' hle => by
            rw [initProps_cons_eq,
                hfuel₁ fuel' (by omega)]
            exact hfuel₂ fuel' (by omega)⟩)
    (fun s => ⟨0, fun _ _ => by simp [evalInit, evalInitT]⟩)
    (fun s o p rest s_mid s_end _hTrigger _hRest ih_trigger ih_rest =>
      ih_trigger.elim fun fuel₁ hfuel₁ =>
        ih_rest.elim fun fuel₂ hfuel₂ =>
          ⟨max fuel₁ fuel₂, fun fuel' hle => by
            rw [evalInit_cons_eq,
                hfuel₁ fuel' (by omega)]
            exact hfuel₂ fuel' (by omega)⟩)
    h

end TAPL.StaticInit
