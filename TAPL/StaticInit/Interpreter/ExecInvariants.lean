/-
# Static Initialization Analysis — Execution Invariants

State manipulation lemmas, preservation of `objState` and `store` through
`triggerInit`/`evalInit`/`initProps`, and the `initProps_writes_all` result.
-/
import TAPL.StaticInit.Graph.Construction
import TAPL.StaticInit.Interpreter.Interpreter

namespace TAPL.StaticInit

/-! ## Execution Invariants -/

/-- `triggerInit` is a no-op on already-initialized objects. -/
lemma triggerInit_initialized (P : Program) (fuel : Nat) (s : State)
    (o : Nat) (hInit : s.objState o = .initialized) :
    triggerInit P fuel s o = s := by
  cases fuel with
  | zero => simp [triggerInit, triggerInitT]
  | succ n => simp [triggerInit, triggerInitT, hInit]

/-- `triggerInit` is a no-op on objects currently being initialized. -/
lemma triggerInit_initializing (P : Program) (fuel : Nat) (s : State)
    (o : Nat) (hInit : s.objState o = .initializing) :
    triggerInit P fuel s o = s := by
  cases fuel with
  | zero => simp [triggerInit, triggerInitT]
  | succ n => simp [triggerInit, triggerInitT, hInit]

/-- Evaluating a literal initializer (no accesses) returns `proper` and
    doesn't change state. -/
lemma evalInit_nil (P : Program) (fuel : Nat) (s : State) :
    evalInit P fuel s [] = (s, .proper) := by
  simp [evalInit, evalInitT]

/-! ## State Manipulation Lemmas -/

@[simp] lemma State.writeProperty_store_self (s : State) (o : Nat) (p : Nat)
    (v : Value) : (s.writeProperty o p v).store o p = some v := by
  simp [State.writeProperty, Function.update_self]

@[simp] lemma State.writeProperty_store_ne_obj (s : State) (o o' : Nat) (p : Nat)
    (v : Value) (h : o ≠ o') : (s.writeProperty o p v).store o' = s.store o' := by
  simp [State.writeProperty, Function.update_of_ne h.symm]

@[simp] lemma State.writeProperty_store_ne_prop (s : State) (o : Nat) (p p' : Nat)
    (v : Value) (h : p ≠ p') : (s.writeProperty o p v).store o p' = s.store o p' := by
  simp [State.writeProperty, Function.update_self, Function.update_of_ne h.symm]

@[simp] lemma State.writeProperty_objState (s : State) (o : Nat) (p : Nat)
    (v : Value) : (s.writeProperty o p v).objState = s.objState := by
  simp [State.writeProperty]

@[simp] lemma State.setObjState_store (s : State) (o : Nat) (st : ObjState) :
    (s.setObjState o st).store = s.store := by
  simp [State.setObjState]

@[simp] lemma State.setObjState_objState_self (s : State) (o : Nat) (st : ObjState) :
    (s.setObjState o st).objState o = st := by
  simp [State.setObjState, Function.update_self]

lemma State.setObjState_objState_ne (s : State) (o o' : Nat) (st : ObjState)
    (h : o ≠ o') : (s.setObjState o st).objState o' = s.objState o' := by
  simp [State.setObjState, Function.update_of_ne h.symm]

/-! ## Mutual Execution Preservation -/

private lemma initProps_cons_eq (P : Program) (fuel : Nat) (s : State) (o : Nat)
    (nextIdx : Nat) (prop : PropDecl) (rest : List PropDecl) :
    initProps P fuel s o nextIdx (prop :: rest) =
      initProps P fuel ((evalInit P fuel s prop.init).1.writeProperty o nextIdx
        (evalInit P fuel s prop.init).2) o (nextIdx + 1) rest := by
  simp [initProps, initPropsT, evalInit]

private lemma evalInit_cons_fst (P : Program) (fuel : Nat) (s : State)
    (o : Nat) (p : Nat) (rest : List PropAccess) :
    (evalInit P fuel s ((o, p) :: rest)).1 =
      (evalInit P fuel (triggerInit P fuel s o) rest).1 := by
  simp [evalInit, evalInitT, triggerInit]

/-! ### Preservation helpers

`evalInit` and `initProps` preserve state properties as long as `triggerInit`
does (at the same fuel level).  These factor out the structural-induction
arguments that would otherwise be duplicated inside every fuel step. -/

private lemma evalInit_objState_of_trigger {P : Program} {fuel : Nat} {o : Nat}
    (h_trig : ∀ s o', s.objState o ≠ .uninitialized →
      (triggerInit P fuel s o').objState o = s.objState o)
    (s : State) (accs : List PropAccess)
    (hNU : s.objState o ≠ .uninitialized) :
    (evalInit P fuel s accs).1.objState o = s.objState o := by
  induction accs generalizing s with
  | nil => simp [evalInit, evalInitT]
  | cons a rest ih =>
    rw [evalInit_cons_fst]
    have ht := h_trig s a.1 hNU
    exact (ih _ (by rw [ht]; exact hNU)).trans ht

private lemma initProps_objState_of_eval {P : Program} {fuel : Nat} {o : Nat}
    (h_eval : ∀ s accs, s.objState o ≠ .uninitialized →
      (evalInit P fuel s accs).1.objState o = s.objState o)
    (s : State) (o' : Nat) (ni : Nat) (props : List PropDecl)
    (hNU : s.objState o ≠ .uninitialized) :
    (initProps P fuel s o' ni props).objState o = s.objState o := by
  induction props generalizing s ni with
  | nil => simp [initProps, initPropsT]
  | cons prop rem ih =>
    rw [initProps_cons_eq]
    have he := h_eval s prop.init hNU
    have hNU' : ((evalInit P fuel s prop.init).1.writeProperty o' ni
        (evalInit P fuel s prop.init).2).objState o ≠ .uninitialized := by
      simp only [State.writeProperty_objState]; rw [he]; exact hNU
    exact (ih _ _ hNU').trans (by simp only [State.writeProperty_objState]; exact he)

private lemma evalInit_store_of_trigger {P : Program} {fuel : Nat} {o : Nat}
    (h_trig_obj : ∀ s o', s.objState o ≠ .uninitialized →
      (triggerInit P fuel s o').objState o = s.objState o)
    (h_trig_st : ∀ s o', s.objState o ≠ .uninitialized →
      (triggerInit P fuel s o').store o = s.store o)
    (s : State) (accs : List PropAccess)
    (hNU : s.objState o ≠ .uninitialized) :
    (evalInit P fuel s accs).1.store o = s.store o := by
  induction accs generalizing s with
  | nil => simp [evalInit, evalInitT]
  | cons a rest ih =>
    rw [evalInit_cons_fst]
    have ho := h_trig_obj s a.1 hNU
    have hs := h_trig_st s a.1 hNU
    exact (ih _ (by rw [ho]; exact hNU)).trans hs

private lemma initProps_store_of_eval {P : Program} {fuel : Nat} {o o' : Nat}
    (h_eval_obj : ∀ s accs, s.objState o ≠ .uninitialized →
      (evalInit P fuel s accs).1.objState o = s.objState o)
    (h_eval_st : ∀ s accs, s.objState o ≠ .uninitialized →
      (evalInit P fuel s accs).1.store o = s.store o)
    (hNE : o ≠ o')
    (s : State) (ni : Nat) (props : List PropDecl)
    (hNU : s.objState o ≠ .uninitialized) :
    (initProps P fuel s o' ni props).store o = s.store o := by
  induction props generalizing s ni with
  | nil => simp [initProps, initPropsT]
  | cons prop rem ih =>
    rw [initProps_cons_eq]
    have he_obj := h_eval_obj s prop.init hNU
    have he_st := h_eval_st s prop.init hNU
    have hw : ((evalInit P fuel s prop.init).1.writeProperty o' ni
        (evalInit P fuel s prop.init).2).store o = s.store o :=
      (State.writeProperty_store_ne_obj _ _ _ _ _ (Ne.symm hNE)).trans he_st
    have hNU' : ((evalInit P fuel s prop.init).1.writeProperty o' ni
        (evalInit P fuel s prop.init).2).objState o ≠ .uninitialized := by
      simp only [State.writeProperty_objState]; rw [he_obj]; exact hNU
    exact (ih _ _ hNU').trans hw

/-! ### Not-initializing preservation helpers -/

private lemma evalInit_not_init_of_trigger {P : Program} {fuel : Nat} {o : Nat}
    (h_trig : ∀ s o', s.objState o ≠ .initializing →
      (triggerInit P fuel s o').objState o ≠ .initializing)
    (s : State) (accs : List PropAccess)
    (hNI : s.objState o ≠ .initializing) :
    (evalInit P fuel s accs).1.objState o ≠ .initializing := by
  induction accs generalizing s with
  | nil => simp [evalInit, evalInitT]; exact hNI
  | cons a rest ih =>
    rw [evalInit_cons_fst]
    exact ih _ (h_trig s a.1 hNI)

private lemma initProps_not_init_of_eval {P : Program} {fuel : Nat} {o : Nat}
    (h_eval : ∀ s accs, s.objState o ≠ .initializing →
      (evalInit P fuel s accs).1.objState o ≠ .initializing)
    (s : State) (o' : Nat) (ni : Nat) (props : List PropDecl)
    (hNI : s.objState o ≠ .initializing) :
    (initProps P fuel s o' ni props).objState o ≠ .initializing := by
  induction props generalizing s ni with
  | nil => simp [initProps, initPropsT]; exact hNI
  | cons prop rem ih =>
    rw [initProps_cons_eq]
    exact ih _ _ (by simp only [State.writeProperty_objState]; exact h_eval s prop.init hNI)

/-! ### Main preservation lemma -/

/-- Combined preservation: execution functions preserve `objState o` for
    non-uninitialized `o`, and preserve `store o` for non-uninitialized `o`. -/
private lemma exec_preserves (P : Program) (fuel : Nat) :
    (∀ s o o', s.objState o ≠ .uninitialized →
      (triggerInit P fuel s o').objState o = s.objState o) ∧
    (∀ s o (accs : List PropAccess), s.objState o ≠ .uninitialized →
      (evalInit P fuel s accs).1.objState o = s.objState o) ∧
    (∀ s o o' nextIdx props, s.objState o ≠ .uninitialized →
      (initProps P fuel s o' nextIdx props).objState o = s.objState o) ∧
    (∀ s o o', s.objState o ≠ .uninitialized →
      (triggerInit P fuel s o').store o = s.store o) ∧
    (∀ s o (accs : List PropAccess), s.objState o ≠ .uninitialized →
      (evalInit P fuel s accs).1.store o = s.store o) ∧
    (∀ s o o' nextIdx props, s.objState o ≠ .uninitialized → o ≠ o' →
      (initProps P fuel s o' nextIdx props).store o = s.store o) := by
  induction fuel with
  | zero =>
    have ht : ∀ (o : Nat) s o', s.objState o ≠ .uninitialized →
        (triggerInit P 0 s o').objState o = s.objState o :=
      fun _ _ _ _ => by simp [triggerInit, triggerInitT]
    have ht_st : ∀ (o : Nat) s o', s.objState o ≠ .uninitialized →
        (triggerInit P 0 s o').store o = s.store o :=
      fun _ _ _ _ => by simp [triggerInit, triggerInitT]
    exact ⟨fun s o o' h => ht o s o' h,
      fun s o accs hNU => evalInit_objState_of_trigger (ht o) s accs hNU,
      fun s o o' ni props hNU => initProps_objState_of_eval
        (fun s accs hNU => evalInit_objState_of_trigger (ht o) s accs hNU)
        s o' ni props hNU,
      fun s o o' h => ht_st o s o' h,
      fun s o accs hNU => evalInit_store_of_trigger (ht o) (ht_st o) s accs hNU,
      fun s o o' ni props hNU hNE => initProps_store_of_eval
        (fun s accs hNU => evalInit_objState_of_trigger (ht o) s accs hNU)
        (fun s accs hNU => evalInit_store_of_trigger (ht o) (ht_st o) s accs hNU)
        hNE s ni props hNU⟩
  | succ n ih =>
    obtain ⟨ih_to, ih_eo, ih_io, ih_ts, ih_es, ih_is⟩ := ih
    -- triggerInit objState at fuel n+1
    have part_to : ∀ s (o : Nat) o', s.objState o ≠ .uninitialized →
        (triggerInit P (n + 1) s o').objState o = s.objState o := by
      intro s o o' hNU
      by_cases hU : s.objState o' = .uninitialized
      · have hNE : o ≠ o' := fun h => hNU (h ▸ hU)
        simp only [triggerInit, triggerInitT, hU]
        cases hF : P[o']? with
        | none =>
          show ((s.setObjState o' .initializing).setObjState o' .initialized).objState o
              = s.objState o
          rw [State.setObjState_objState_ne _ _ _ _ (Ne.symm hNE),
              State.setObjState_objState_ne _ _ _ _ (Ne.symm hNE)]
        | some obj =>
          show ((initPropsT P n (s.setObjState o' .initializing) o' 0 obj.props).1.setObjState
              o' .initialized).objState o = s.objState o
          rw [State.setObjState_objState_ne _ _ _ _ (Ne.symm hNE)]
          change (initProps P n (s.setObjState o' .initializing) o' 0 obj.props).objState o
              = s.objState o
          have h1 : (s.setObjState o' .initializing).objState o = s.objState o :=
            State.setObjState_objState_ne _ _ _ _ (Ne.symm hNE)
          rw [ih_io (s.setObjState o' .initializing) o o' 0 obj.props (by rw [h1]; exact hNU)]
          exact h1
      · cases hst : s.objState o' with
        | uninitialized => exact absurd hst hU
        | initializing => simp [triggerInit_initializing P (n + 1) s o' hst]
        | initialized => simp [triggerInit_initialized P (n + 1) s o' hst]
    -- triggerInit store at fuel n+1
    have part_ts : ∀ s (o : Nat) o', s.objState o ≠ .uninitialized →
        (triggerInit P (n + 1) s o').store o = s.store o := by
      intro s o o' hNU
      by_cases hU : s.objState o' = .uninitialized
      · have hNE : o ≠ o' := fun h => hNU (h ▸ hU)
        simp only [triggerInit, triggerInitT, hU]
        cases hF : P[o']? with
        | none =>
          show ((s.setObjState o' .initializing).setObjState o' .initialized).store o
              = s.store o
          simp [State.setObjState_store]
        | some obj =>
          show ((initPropsT P n (s.setObjState o' .initializing) o' 0 obj.props).1.setObjState
              o' .initialized).store o = s.store o
          rw [State.setObjState_store]
          change (initProps P n (s.setObjState o' .initializing) o' 0 obj.props).store o
              = s.store o
          have h1o : (s.setObjState o' .initializing).objState o = s.objState o :=
            State.setObjState_objState_ne _ _ _ _ (Ne.symm hNE)
          rw [ih_is (s.setObjState o' .initializing) o o' 0 obj.props
            (by rw [h1o]; exact hNU) hNE]
          simp [State.setObjState_store]
      · cases hst : s.objState o' with
        | uninitialized => exact absurd hst hU
        | initializing => simp [triggerInit_initializing P (n + 1) s o' hst]
        | initialized => simp [triggerInit_initialized P (n + 1) s o' hst]
    -- Reorder arguments for helper compatibility: helpers expect ∀ s o', with o fixed
    have part_to' : ∀ (o : Nat) s o', s.objState o ≠ .uninitialized →
        (triggerInit P (n + 1) s o').objState o = s.objState o :=
      fun o s o' h => part_to s o o' h
    have part_ts' : ∀ (o : Nat) s o', s.objState o ≠ .uninitialized →
        (triggerInit P (n + 1) s o').store o = s.store o :=
      fun o s o' h => part_ts s o o' h
    -- evalInit and initProps follow from the helpers
    exact ⟨part_to,
      fun s o accs hNU => evalInit_objState_of_trigger (part_to' o) s accs hNU,
      fun s o o' ni props hNU => initProps_objState_of_eval
        (fun s accs hNU => evalInit_objState_of_trigger (part_to' o) s accs hNU)
        s o' ni props hNU,
      part_ts,
      fun s o accs hNU => evalInit_store_of_trigger (part_to' o) (part_ts' o) s accs hNU,
      fun s o o' ni props hNU hNE => initProps_store_of_eval
        (fun s accs hNU => evalInit_objState_of_trigger (part_to' o) s accs hNU)
        (fun s accs hNU => evalInit_store_of_trigger (part_to' o) (part_ts' o) s accs hNU)
        hNE s ni props hNU⟩

private lemma exec_preserves_not_initializing (P : Program) (fuel : Nat) :
    (∀ s o o', s.objState o ≠ .initializing →
      (triggerInit P fuel s o').objState o ≠ .initializing) ∧
    (∀ s o (accs : List PropAccess), s.objState o ≠ .initializing →
      (evalInit P fuel s accs).1.objState o ≠ .initializing) ∧
    (∀ s o o' nextIdx props, s.objState o ≠ .initializing →
      (initProps P fuel s o' nextIdx props).objState o ≠ .initializing) := by
  induction fuel with
  | zero =>
    have ht : ∀ (o : Nat) s o', s.objState o ≠ .initializing →
        (triggerInit P 0 s o').objState o ≠ .initializing :=
      fun _ _ _ h => by simp [triggerInit, triggerInitT]; exact h
    exact ⟨fun s o o' h => ht o s o' h,
      fun s o accs h => evalInit_not_init_of_trigger (ht o) s accs h,
      fun s o o' ni props h => initProps_not_init_of_eval
        (fun s accs h => evalInit_not_init_of_trigger (ht o) s accs h) s o' ni props h⟩
  | succ n ih =>
    obtain ⟨ih_t, ih_e, ih_i⟩ := ih
    have part_t : ∀ s (o : Nat) o', s.objState o ≠ .initializing →
        (triggerInit P (n + 1) s o').objState o ≠ .initializing := by
      intro s o o' hNI
      by_cases hU : s.objState o' = .uninitialized
      · -- trigger fires on o'
        by_cases hEq : o = o'
        · -- o = o': result has objState o = .initialized ≠ .initializing
          subst hEq
          simp only [triggerInit, triggerInitT, hU]
          cases hF : P[o]? with
          | none =>
            show ((s.setObjState o .initializing).setObjState o .initialized).objState o
                ≠ .initializing
            simp [State.setObjState_objState_self]
          | some obj =>
            show ((initPropsT P n (s.setObjState o .initializing) o 0 obj.props).1.setObjState
                o .initialized).objState o ≠ .initializing
            simp [State.setObjState_objState_self]
        · -- o ≠ o': case split on s.objState o
          cases hst : s.objState o with
          | initializing => exact absurd hst hNI
          | initialized =>
            -- preserved by exec_preserves (already proved for all fuel)
            rw [(exec_preserves P (n + 1)).1 s o o' (by rw [hst]; decide), hst]; decide
          | uninitialized =>
            -- o is uninitialized; by IH at fuel n, initProps won't leave o as .initializing
            simp only [triggerInit, triggerInitT, hU]
            cases hF : P[o']? with
            | none =>
              show ((s.setObjState o' .initializing).setObjState o' .initialized).objState o
                  ≠ .initializing
              rw [State.setObjState_objState_ne _ _ _ _ (Ne.symm hEq),
                  State.setObjState_objState_ne _ _ _ _ (Ne.symm hEq)]
              exact hNI
            | some obj =>
              show ((initPropsT P n (s.setObjState o' .initializing) o' 0 obj.props).1.setObjState
                  o' .initialized).objState o ≠ .initializing
              rw [State.setObjState_objState_ne _ _ _ _ (Ne.symm hEq)]
              change (initProps P n (s.setObjState o' .initializing) o' 0 obj.props).objState o
                  ≠ .initializing
              exact ih_i (s.setObjState o' .initializing) o o' 0 obj.props (by
                rw [State.setObjState_objState_ne _ _ _ _ (Ne.symm hEq), hst]; decide)
      · -- o' is not uninitialized: triggerInit is a skip
        cases hst : s.objState o' with
        | uninitialized => exact absurd hst hU
        | initializing => rw [triggerInit_initializing P (n + 1) s o' hst]; exact hNI
        | initialized => rw [triggerInit_initialized P (n + 1) s o' hst]; exact hNI
    -- Reorder for helpers
    have part_t' : ∀ (o : Nat) s o', s.objState o ≠ .initializing →
        (triggerInit P (n + 1) s o').objState o ≠ .initializing :=
      fun o s o' h => part_t s o o' h
    exact ⟨part_t,
      fun s o accs h => evalInit_not_init_of_trigger (part_t' o) s accs h,
      fun s o o' ni props h => initProps_not_init_of_eval
        (fun s accs h => evalInit_not_init_of_trigger (part_t' o) s accs h) s o' ni props h⟩

-- Convenience extractors
lemma triggerInit_not_initializing (P : Program) (fuel : Nat)
    (s : State) (o o' : Nat) (h : s.objState o ≠ .initializing) :
    (triggerInit P fuel s o').objState o ≠ .initializing :=
  (exec_preserves_not_initializing P fuel).1 s o o' h

lemma evalInit_not_initializing (P : Program) (fuel : Nat)
    (s : State) (o : Nat) (accs : List PropAccess)
    (h : s.objState o ≠ .initializing) :
    (evalInit P fuel s accs).1.objState o ≠ .initializing :=
  (exec_preserves_not_initializing P fuel).2.1 s o accs h

lemma initProps_not_initializing (P : Program) (fuel : Nat)
    (s : State) (o o' : Nat) (nextIdx : Nat) (props : List PropDecl)
    (h : s.objState o ≠ .initializing) :
    (initProps P fuel s o' nextIdx props).objState o ≠ .initializing :=
  (exec_preserves_not_initializing P fuel).2.2 s o o' nextIdx props h

lemma triggerInit_preserves_objState (P : Program) (fuel : Nat)
    (s : State) (o o' : Nat) (h : s.objState o ≠ .uninitialized) :
    (triggerInit P fuel s o').objState o = s.objState o :=
  (exec_preserves P fuel).1 s o o' h

lemma evalInit_preserves_objState (P : Program) (fuel : Nat)
    (s : State) (o : Nat) (accs : List PropAccess)
    (h : s.objState o ≠ .uninitialized) :
    (evalInit P fuel s accs).1.objState o = s.objState o :=
  (exec_preserves P fuel).2.1 s o accs h

lemma triggerInit_preserves_store (P : Program) (fuel : Nat)
    (s : State) (o o' : Nat) (h : s.objState o ≠ .uninitialized) :
    (triggerInit P fuel s o').store o = s.store o :=
  (exec_preserves P fuel).2.2.2.1 s o o' h

lemma evalInit_preserves_store (P : Program) (fuel : Nat)
    (s : State) (o : Nat) (accs : List PropAccess)
    (h : s.objState o ≠ .uninitialized) :
    (evalInit P fuel s accs).1.store o = s.store o :=
  (exec_preserves P fuel).2.2.2.2.1 s o accs h

/-! ## initProps Writes All Properties -/

/-- `initProps` never erases a property that was already written. -/
private lemma initProps_store_ne_none (P : Program) (fuel : Nat)
    (s : State) (o : Nat) (nextIdx : Nat) (props : List PropDecl) (p : Nat)
    (hNU : s.objState o ≠ .uninitialized)
    (hSome : s.store o p ≠ none) :
    (initProps P fuel s o nextIdx props).store o p ≠ none := by
  induction props generalizing s nextIdx with
  | nil => simp [initProps, initPropsT]; exact hSome
  | cons prop rem ih =>
    rw [initProps_cons_eq]
    have he_obj := evalInit_preserves_objState P fuel s o prop.init hNU
    have he_st := evalInit_preserves_store P fuel s o prop.init hNU
    have hNU' : ((evalInit P fuel s prop.init).1.writeProperty o nextIdx
        (evalInit P fuel s prop.init).2).objState o ≠ .uninitialized := by
      simp only [State.writeProperty_objState]; rw [he_obj]; exact hNU
    apply ih _ _ hNU'
    by_cases hp : p = nextIdx
    · subst hp; simp [State.writeProperty_store_self]
    · rw [State.writeProperty_store_ne_prop _ _ _ _ _ (Ne.symm hp)]
      rw [show (evalInit P fuel s prop.init).1.store o p = s.store o p from
        congr_fun he_st p]
      exact hSome

/-- After `initProps` starting at index `startIdx`, each property index in
    `[startIdx, startIdx + props.length)` has been written to `store`. -/
private lemma initProps_writes_all (P : Program) (fuel : Nat)
    (s : State) (o : Nat) (startIdx : Nat) (props : List PropDecl)
    (hNU : s.objState o ≠ .uninitialized)
    (k : Nat) (hk : k < props.length) :
    (initProps P fuel s o startIdx props).store o (startIdx + k) ≠ none := by
  induction props generalizing s startIdx k with
  | nil => simp at hk
  | cons prop rem ih =>
    rw [initProps_cons_eq]
    have he_obj := evalInit_preserves_objState P fuel s o prop.init hNU
    have he_st := evalInit_preserves_store P fuel s o prop.init hNU
    have hNU' : ((evalInit P fuel s prop.init).1.writeProperty o startIdx
        (evalInit P fuel s prop.init).2).objState o ≠ .uninitialized := by
      simp only [State.writeProperty_objState]; rw [he_obj]; exact hNU
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      apply initProps_store_ne_none P fuel _ o (startIdx + 1) rem startIdx hNU'
      simp [State.writeProperty_store_self]
    | succ k' =>
      have hk' : k' < rem.length := by simp at hk; omega
      have : startIdx + (k' + 1) = (startIdx + 1) + k' := by omega
      rw [this]
      exact ih _ _ hNU' k' hk'

/-- After `triggerInit` on an uninitialized object, all its properties are written. -/
lemma triggerInit_writes_all (P : Program) (fuel : Nat)
    (s : State) (o : Nat) (obj : ObjDecl)
    (hUninit : s.objState o = .uninitialized) (hFind : P[o]? = some obj)
    (k : Nat) (hk : k < obj.props.length) :
    (triggerInit P (fuel + 1) s o).store o k ≠ none := by
  simp only [triggerInit, triggerInitT, hUninit, hFind, State.setObjState_store]
  have : 0 + k = k := by omega
  rw [← this]
  exact initProps_writes_all P fuel _ o 0 obj.props (by simp) k hk

end TAPL.StaticInit
