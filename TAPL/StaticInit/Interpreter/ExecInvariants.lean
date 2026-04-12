/-
# Static Initialization Analysis — Execution Invariants

State manipulation lemmas and preservation of `initState` through
`triggerInit`/`evalInit`/`initProps`.
-/
import TAPL.StaticInit.Graph.Construction
import TAPL.StaticInit.Interpreter.Interpreter

namespace TAPL.StaticInit

/-! ## Execution Invariants -/

/-- `triggerInit` is a no-op on non-uninitialized objects. -/
lemma triggerInit_not_uninit (P : Program) (fuel : Nat) (s : State)
    (o : Nat) (h : s.initState o ≠ .uninitialized) :
    triggerInit P fuel s o = s := by
  cases fuel with
  | zero => simp [triggerInit, triggerInitT]
  | succ n =>
    unfold triggerInit triggerInitT
    split <;> simp_all

/-- Evaluating a literal initializer (no accesses) doesn't change state. -/
lemma evalInit_nil (P : Program) (fuel : Nat) (s : State) :
    evalInit P fuel s [] = s := by
  simp [evalInit, evalInitT]

/-! ## State Manipulation Lemmas -/

@[simp] lemma State.beginInit_self (s : State) (o : Nat) :
    (s.beginInit o).initState o = .initializing 0 := by
  simp [State.beginInit, Function.update_self]

lemma State.beginInit_ne (s : State) (o o' : Nat) (h : o ≠ o') :
    (s.beginInit o).initState o' = s.initState o' := by
  simp [State.beginInit, Function.update_of_ne h.symm]

@[simp] lemma State.advanceInit_self (s : State) (o : Nat) (p : Nat) :
    (s.advanceInit o p).initState o = .initializing (p + 1) := by
  simp [State.advanceInit, Function.update_self]

lemma State.advanceInit_ne (s : State) (o o' : Nat) (p : Nat) (h : o ≠ o') :
    (s.advanceInit o p).initState o' = s.initState o' := by
  simp [State.advanceInit, Function.update_of_ne h.symm]

@[simp] lemma State.finishInit_self (s : State) (o : Nat) :
    (s.finishInit o).initState o = .initialized := by
  simp [State.finishInit, Function.update_self]

lemma State.finishInit_ne (s : State) (o o' : Nat) (h : o ≠ o') :
    (s.finishInit o).initState o' = s.initState o' := by
  simp [State.finishInit, Function.update_of_ne h.symm]

/-! ## Mutual Execution Preservation -/

private lemma initProps_cons_eq (P : Program) (fuel : Nat) (s : State) (o : Nat)
    (nextIdx : Nat) (prop : PropDecl) (rest : List PropDecl) :
    initProps P fuel s o nextIdx (prop :: rest) =
      initProps P fuel ((evalInit P fuel s prop.init).advanceInit o nextIdx)
        o (nextIdx + 1) rest := by
  simp [initProps, initPropsT, evalInit]

private lemma evalInit_cons_eq (P : Program) (fuel : Nat) (s : State)
    (o : Nat) (p : Nat) (rest : List PropAccess) :
    evalInit P fuel s ((o, p) :: rest) =
      evalInit P fuel (triggerInit P fuel s o) rest := by
  simp [evalInit, evalInitT, triggerInit]

/-- Execution preserves `initState o` for non-uninitialized `o`. -/
private lemma exec_preserves (P : Program) (fuel : Nat) :
    (∀ s o o', s.initState o ≠ .uninitialized →
      (triggerInit P fuel s o').initState o = s.initState o) ∧
    (∀ s o (accs : List PropAccess), s.initState o ≠ .uninitialized →
      (evalInit P fuel s accs).initState o = s.initState o) ∧
    (∀ s o o' nextIdx props, o ≠ o' → s.initState o ≠ .uninitialized →
      (initProps P fuel s o' nextIdx props).initState o = s.initState o) := by
  induction fuel with
  | zero =>
    have h_id : ∀ s o', triggerInit P 0 s o' = s := fun s o' => by
      simp [triggerInit, triggerInitT]
    have h_eval_id : ∀ s (accs : List PropAccess), evalInit P 0 s accs = s := by
      intro s accs; induction accs with
      | nil => simp [evalInit, evalInitT]
      | cons a rest ih => obtain ⟨o', p⟩ := a; rw [evalInit_cons_eq, h_id]; exact ih
    refine ⟨fun s o o' _ => by rw [h_id], fun s o accs _ => by rw [h_eval_id], ?_⟩
    intro s o o' nextIdx props hne h
    induction props generalizing s nextIdx with
    | nil => simp [initProps, initPropsT]
    | cons prop rest ih =>
      rw [initProps_cons_eq, h_eval_id]
      have h_adv := State.advanceInit_ne s o' o nextIdx (Ne.symm hne)
      exact (ih _ _ (by rw [h_adv]; exact h)).trans h_adv
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    -- Part 1: triggerInit at fuel n+1
    have h1 : ∀ s o o', s.initState o ≠ .uninitialized →
        (triggerInit P (n + 1) s o').initState o = s.initState o := by
      intro s o o' h
      by_cases heq : o = o'
      · subst heq; rw [triggerInit_not_uninit P (n + 1) s o h]
      · by_cases h' : s.initState o' = .uninitialized
        · -- o' is uninitialized: full init sequence
          cases h_prog : P[o']? with
          | none =>
            have h_red : triggerInit P (n + 1) s o' = (s.beginInit o').finishInit o' := by
              simp [triggerInit, triggerInitT, h', h_prog]
            rw [h_red, State.finishInit_ne _ _ _ (Ne.symm heq),
                State.beginInit_ne _ _ _ (Ne.symm heq)]
          | some obj =>
            have h_red : triggerInit P (n + 1) s o' =
                (initProps P n (s.beginInit o') o' 0 obj.props).finishInit o' := by
              simp [triggerInit, triggerInitT, h', h_prog, initProps]
            have h_begin := State.beginInit_ne s o' o (Ne.symm heq)
            have h_nu : (s.beginInit o').initState o ≠ .uninitialized := by rw [h_begin]; exact h
            rw [h_red, State.finishInit_ne _ _ _ (Ne.symm heq), ih3 _ _ _ _ _ heq h_nu, h_begin]
        · rw [triggerInit_not_uninit P (n + 1) s o' h']
    -- Part 2: evalInit at fuel n+1
    have h2 : ∀ s o (accs : List PropAccess), s.initState o ≠ .uninitialized →
        (evalInit P (n + 1) s accs).initState o = s.initState o := by
      intro s o accs h
      induction accs generalizing s with
      | nil => simp [evalInit, evalInitT]
      | cons a rest ih_list =>
        obtain ⟨o', p⟩ := a
        rw [evalInit_cons_eq]
        have h_t := h1 s o o' h
        exact (ih_list _ (by rw [h_t]; exact h)).trans h_t
    -- Part 3: initProps at fuel n+1
    have h3 : ∀ s o o' nextIdx props, o ≠ o' → s.initState o ≠ .uninitialized →
        (initProps P (n + 1) s o' nextIdx props).initState o = s.initState o := by
      intro s o o' nextIdx props hne h
      induction props generalizing s nextIdx with
      | nil => simp [initProps, initPropsT]
      | cons prop rest ih_list =>
        rw [initProps_cons_eq]
        have h_ev := h2 s o prop.init h
        have h_adv := State.advanceInit_ne (evalInit P (n + 1) s prop.init) o' o nextIdx (Ne.symm hne)
        exact (ih_list _ _ (by rw [h_adv, h_ev]; exact h)).trans (h_adv.trans h_ev)
    exact ⟨h1, h2, h3⟩

lemma triggerInit_preserves_initState (P : Program) (fuel : Nat)
    (s : State) (o o' : Nat) (h : s.initState o ≠ .uninitialized) :
    (triggerInit P fuel s o').initState o = s.initState o :=
  (exec_preserves P fuel).1 s o o' h

lemma evalInit_preserves_initState (P : Program) (fuel : Nat)
    (s : State) (o : Nat) (accs : List PropAccess)
    (h : s.initState o ≠ .uninitialized) :
    (evalInit P fuel s accs).initState o = s.initState o :=
  (exec_preserves P fuel).2.1 s o accs h

lemma initProps_preserves_initState (P : Program) (fuel : Nat)
    (s : State) (o o' : Nat) (nextIdx : Nat) (props : List PropDecl)
    (hne : o ≠ o') (h : s.initState o ≠ .uninitialized) :
    (initProps P fuel s o' nextIdx props).initState o = s.initState o :=
  (exec_preserves P fuel).2.2 s o o' nextIdx props hne h

end TAPL.StaticInit
