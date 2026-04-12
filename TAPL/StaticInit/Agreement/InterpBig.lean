/-
# Static Initialization Analysis — Big-Step / Interpreter Agreement

Proves that the fuel-based interpreter (`triggerInit`, `evalInit`, `initProps`)
computes exactly the states described by the big-step inductive semantics
(`TriggerInit`, `EvalInit`, `InitProps`), given sufficient fuel.

## Note on the forward direction (interpreter → big-step)

The original forward-direction theorems claimed that `triggerInit P (fuel+1) s o`
satisfies `TriggerInit P s o _` for **all** fuel. This is false: when fuel is
insufficient for the recursion depth (e.g., nested cross-object dependencies),
inner `triggerInit` calls at fuel 0 become no-ops, and the resulting state does
not satisfy the big-step relation (which requires full recursive triggering).

The backward direction (big-step → interpreter) is the correct and more useful
statement: it guarantees that every big-step derivation is faithfully computed
by the interpreter with sufficient fuel.
-/
import TAPL.StaticInit.Semantics.BigStep
import TAPL.StaticInit.Interpreter.ExecInvariants

namespace TAPL.StaticInit

/-! ## Interpreter Unfolding Lemmas -/

@[simp] private lemma triggerInit_zero (P : Program) (s : State) (o : Nat) :
    triggerInit P 0 s o = s := by
  simp [triggerInit, triggerInitT]

@[simp] private lemma evalInit_nil_eq (P : Program) (fuel : Nat) (s : State) :
    evalInit P fuel s [] = (s, Value.proper) := by
  simp [evalInit, evalInitT]

@[simp] private lemma initProps_nil_eq (P : Program) (fuel : Nat) (s : State)
    (o ni : Nat) : initProps P fuel s o ni [] = s := by
  simp [initProps, initPropsT]

private lemma triggerInit_succ_uninit_known (P : Program) (fuel : Nat)
    (s : State) (o : Nat) (obj : ObjDecl)
    (hUninit : s.objState o = .uninitialized) (hFind : P[o]? = some obj) :
    triggerInit P (fuel + 1) s o =
      (initProps P fuel (s.setObjState o .initializing) o 0 obj.props).setObjState
        o .initialized := by
  simp [triggerInit, triggerInitT, hUninit, hFind, initProps]

private lemma triggerInit_succ_uninit_unknown (P : Program) (fuel : Nat)
    (s : State) (o : Nat)
    (hUninit : s.objState o = .uninitialized) (hFind : P[o]? = none) :
    triggerInit P (fuel + 1) s o =
      (s.setObjState o .initializing).setObjState o .initialized := by
  simp [triggerInit, triggerInitT, hUninit, hFind]

private lemma evalInit_cons_eq (P : Program) (fuel : Nat) (s : State)
    (ot pt : Nat) (rest : List PropAccess) :
    evalInit P fuel s ((ot, pt) :: rest) =
      ((evalInit P fuel (triggerInit P fuel s ot) rest).1,
       (match (triggerInit P fuel s ot).store ot pt with
        | some v => v | none => .poison).combine
       (evalInit P fuel (triggerInit P fuel s ot) rest).2) := by
  simp only [evalInit, evalInitT, triggerInit]; rfl

private lemma initProps_cons (P : Program) (fuel : Nat) (s : State)
    (o ni : Nat) (prop : PropDecl) (rem : List PropDecl) :
    initProps P fuel s o ni (prop :: rem) =
      initProps P fuel
        ((evalInit P fuel s prop.init).1.writeProperty o ni
          (evalInit P fuel s prop.init).2)
        o (ni + 1) rem := by
  simp [initProps, initPropsT, evalInit]

/-! ## Backward: Big-Step → Interpreter

If the big-step relation holds, then the interpreter computes the same result
with sufficient fuel. The motives include fuel monotonicity (∀ fuel' ≥ fuel)
to handle the cons cases where eval and rest share the same fuel parameter. -/

section Backward

variable (P : Program)

private abbrev MT' (s : State) (o : Nat) (s' : State)
    (_ : TriggerInit P s o s') : Prop :=
  ∃ fuel, ∀ fuel', fuel' ≥ fuel → triggerInit P fuel' s o = s'

private abbrev MI' (s : State) (o : Nat) (ni : Nat) (ps : List PropDecl)
    (s' : State) (_ : InitProps P s o ni ps s') : Prop :=
  ∃ fuel, ∀ fuel', fuel' ≥ fuel → initProps P fuel' s o ni ps = s'

private abbrev ME' (s : State) (acs : List PropAccess) (s' : State) (v : Value)
    (_ : EvalInit P s acs s' v) : Prop :=
  ∃ fuel, ∀ fuel', fuel' ≥ fuel → evalInit P fuel' s acs = (s', v)

private theorem caseSkip' (s : State) (o : Nat)
    (hNotUninit : s.objState o ≠ .uninitialized) :
    MT' P s o s (TriggerInit.skip s o hNotUninit) :=
  ⟨0, fun fuel' _ => by
    cases hst : s.objState o with
    | uninitialized => exact absurd hst hNotUninit
    | initializing => exact triggerInit_initializing P fuel' s o hst
    | initialized => exact triggerInit_initialized P fuel' s o hst⟩

private theorem caseInitKnown' (s : State) (o : Nat) (obj : ObjDecl)
    (s' : State) (hUninit : s.objState o = .uninitialized)
    (hFind : P[o]? = some obj)
    (hProps : InitProps P (s.setObjState o .initializing) o 0 obj.props s')
    (ih : MI' P (s.setObjState o .initializing) o 0 obj.props s' hProps) :
    MT' P s o (s'.setObjState o .initialized)
      (TriggerInit.initKnown s o obj s' hUninit hFind hProps) := by
  obtain ⟨fuel_p, hfp⟩ := ih
  exact ⟨fuel_p + 1, fun fuel' hge => by
    cases fuel' with
    | zero => omega
    | succ m =>
      rw [triggerInit_succ_uninit_known P m s o obj hUninit hFind]
      rw [hfp m (by omega)]⟩

private theorem caseInitUnknown' (s : State) (o : Nat)
    (hUninit : s.objState o = .uninitialized) (hFind : P[o]? = none) :
    MT' P s o ((s.setObjState o .initializing).setObjState o .initialized)
      (TriggerInit.initUnknown s o hUninit hFind) :=
  ⟨1, fun fuel' hge => by
    cases fuel' with
    | zero => omega
    | succ m => exact triggerInit_succ_uninit_unknown P m s o hUninit hFind⟩

private theorem caseNilI' (s : State) (o : Nat) (ni : Nat) :
    MI' P s o ni [] s (InitProps.nil s o ni) :=
  ⟨0, fun fuel' _ => initProps_nil_eq P fuel' s o ni⟩

private theorem caseConsI' (s : State) (o : Nat) (ni : Nat)
    (prop : PropDecl) (rem : List PropDecl) (s' : State) (v : Value)
    (s'' : State)
    (hEval : EvalInit P s prop.init s' v)
    (hRest : InitProps P (s'.writeProperty o ni v) o (ni + 1) rem s'')
    (ih_eval : ME' P s prop.init s' v hEval)
    (ih_rest : MI' P (s'.writeProperty o ni v) o (ni + 1) rem s'' hRest) :
    MI' P s o ni (prop :: rem) s''
      (InitProps.cons s o ni prop rem s' v s'' hEval hRest) := by
  obtain ⟨fuel_e, hfe⟩ := ih_eval
  obtain ⟨fuel_r, hfr⟩ := ih_rest
  exact ⟨max fuel_e fuel_r, fun fuel' hge => by
    rw [initProps_cons P fuel' s o ni prop rem]
    have he := hfe fuel' (by omega)
    rw [show (evalInit P fuel' s prop.init).1 = s' from by rw [he]]
    rw [show (evalInit P fuel' s prop.init).2 = v from by rw [he]]
    exact hfr fuel' (by omega)⟩

private theorem caseNilE' (s : State) :
    ME' P s [] s .proper (EvalInit.nil s) :=
  ⟨0, fun fuel' _ => evalInit_nil_eq P fuel' s⟩

private theorem caseConsE' (s : State) (ot pt : Nat)
    (rest : List PropAccess) (s_mid s_final : State)
    (rv rv_rest : Value)
    (hTrig : TriggerInit P s ot s_mid)
    (hRead : rv = match s_mid.store ot pt with | some v => v | none => .poison)
    (hRestEv : EvalInit P s_mid rest s_final rv_rest)
    (ih_trig : MT' P s ot s_mid hTrig)
    (ih_rest : ME' P s_mid rest s_final rv_rest hRestEv) :
    ME' P s ((ot, pt) :: rest) s_final (rv.combine rv_rest)
      (EvalInit.cons s ot pt rest s_mid s_final rv rv_rest hTrig hRead hRestEv) := by
  obtain ⟨fuel_t, hft⟩ := ih_trig
  obtain ⟨fuel_r, hfr⟩ := ih_rest
  exact ⟨max fuel_t fuel_r, fun fuel' hge => by
    rw [evalInit_cons_eq]
    have ht := hft fuel' (by omega)
    have hr := hfr fuel' (by omega)
    rw [ht]
    rw [show (evalInit P fuel' s_mid rest).1 = s_final from by rw [hr]]
    rw [show (evalInit P fuel' s_mid rest).2 = rv_rest from by rw [hr]]
    rw [hRead]⟩

end Backward

/-- `TriggerInit` determines the interpreter result: there exists a fuel level
    such that the interpreter produces the same state, and increasing fuel
    beyond that level does not change the result. -/
theorem TriggerInit_determines_triggerInit (P : Program) (s s' : State)
    (o : Nat) (h : TriggerInit P s o s') :
    ∃ fuel, triggerInit P fuel s o = s' :=
  let ⟨fuel, hf⟩ := @TriggerInit.rec P (MT' P) (MI' P) (ME' P)
    (caseSkip' P) (caseInitKnown' P) (caseInitUnknown' P)
    (caseNilI' P) (caseConsI' P) (caseNilE' P) (caseConsE' P)
    s o s' h
  ⟨fuel, hf fuel (Nat.le_refl fuel)⟩

/-- `EvalInit` determines the interpreter result. -/
theorem EvalInit_determines_evalInit (P : Program) (s s' : State)
    (accs : List PropAccess) (v : Value)
    (h : EvalInit P s accs s' v) :
    ∃ fuel, evalInit P fuel s accs = (s', v) :=
  let ⟨fuel, hf⟩ := @EvalInit.rec P (MT' P) (MI' P) (ME' P)
    (caseSkip' P) (caseInitKnown' P) (caseInitUnknown' P)
    (caseNilI' P) (caseConsI' P) (caseNilE' P) (caseConsE' P)
    s accs s' v h
  ⟨fuel, hf fuel (Nat.le_refl fuel)⟩

/-- `InitProps` determines the interpreter result. -/
theorem InitProps_determines_initProps (P : Program) (s s' : State)
    (o : Nat) (nextIdx : Nat) (props : List PropDecl)
    (h : InitProps P s o nextIdx props s') :
    ∃ fuel, initProps P fuel s o nextIdx props = s' :=
  let ⟨fuel, hf⟩ := @InitProps.rec P (MT' P) (MI' P) (ME' P)
    (caseSkip' P) (caseInitKnown' P) (caseInitUnknown' P)
    (caseNilI' P) (caseConsI' P) (caseNilE' P) (caseConsE' P)
    s o nextIdx props s' h
  ⟨fuel, hf fuel (Nat.le_refl fuel)⟩

/-! ## Stable variants (preserving fuel monotonicity)

These keep the full `∀ fuel' ≥ fuel` quantifier, needed for fuel stability. -/

/-- Strong form: every big-step `TriggerInit` derivation is faithfully computed
    by the interpreter at any sufficiently large fuel level. -/
theorem TriggerInit_determines_triggerInit_stable (P : Program) (s s' : State)
    (o : Nat) (h : TriggerInit P s o s') :
    ∃ fuel, ∀ fuel', fuel' ≥ fuel → triggerInit P fuel' s o = s' :=
  @TriggerInit.rec P (MT' P) (MI' P) (ME' P)
    (caseSkip' P) (caseInitKnown' P) (caseInitUnknown' P)
    (caseNilI' P) (caseConsI' P) (caseNilE' P) (caseConsE' P)
    s o s' h

/-- Strong form for `EvalInit`. -/
theorem EvalInit_determines_evalInit_stable (P : Program) (s s' : State)
    (accs : List PropAccess) (v : Value)
    (h : EvalInit P s accs s' v) :
    ∃ fuel, ∀ fuel', fuel' ≥ fuel → evalInit P fuel' s accs = (s', v) :=
  @EvalInit.rec P (MT' P) (MI' P) (ME' P)
    (caseSkip' P) (caseInitKnown' P) (caseInitUnknown' P)
    (caseNilI' P) (caseConsI' P) (caseNilE' P) (caseConsE' P)
    s accs s' v h

/-- Strong form for `InitProps`. -/
theorem InitProps_determines_initProps_stable (P : Program) (s s' : State)
    (o : Nat) (nextIdx : Nat) (props : List PropDecl)
    (h : InitProps P s o nextIdx props s') :
    ∃ fuel, ∀ fuel', fuel' ≥ fuel → initProps P fuel' s o nextIdx props = s' :=
  @InitProps.rec P (MT' P) (MI' P) (ME' P)
    (caseSkip' P) (caseInitKnown' P) (caseInitUnknown' P)
    (caseNilI' P) (caseConsI' P) (caseNilE' P) (caseConsE' P)
    s o nextIdx props s' h

end TAPL.StaticInit
