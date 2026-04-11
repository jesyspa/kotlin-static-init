/-
# Static Initialization Analysis — Execution Invariants

State manipulation lemmas, preservation of `objState` and `store` through
`triggerInit`/`evalInit`/`initProps`, and the `initProps_writes_all` result.
-/
import TAPL.StaticInit.Construction
import TAPL.StaticInit.Interpreter

namespace TAPL.StaticInit

/-! ## Execution Invariants -/

/-- `triggerInit` is a no-op on already-initialized objects. -/
lemma triggerInit_initialized (P : Program) (fuel : Nat) (s : State)
    (o : ObjName) (hInit : s.objState o = .initialized) :
    triggerInit P fuel s o = s := by
  cases fuel with
  | zero => simp [triggerInit]
  | succ n => simp [triggerInit, hInit]

/-- `triggerInit` is a no-op on objects currently being initialized. -/
lemma triggerInit_initializing (P : Program) (fuel : Nat) (s : State)
    (o : ObjName) (hInit : s.objState o = .initializing) :
    triggerInit P fuel s o = s := by
  cases fuel with
  | zero => simp [triggerInit]
  | succ n => simp [triggerInit, hInit]

/-- Evaluating a literal initializer (no accesses) returns `proper` and
    doesn't change state. -/
lemma evalInit_nil (P : Program) (fuel : Nat) (s : State) :
    evalInit P fuel s [] = (s, .proper) := by
  simp [evalInit]

/-! ## State Manipulation Lemmas -/

@[simp] lemma State.writeProperty_store_self (s : State) (o : ObjName) (p : PropName)
    (v : Value) : (s.writeProperty o p v).store o p = some v := by
  simp [State.writeProperty, Function.update_self]

@[simp] lemma State.writeProperty_store_ne_obj (s : State) (o o' : ObjName) (p : PropName)
    (v : Value) (h : o ≠ o') : (s.writeProperty o p v).store o' = s.store o' := by
  simp [State.writeProperty, Function.update_of_ne h.symm]

@[simp] lemma State.writeProperty_store_ne_prop (s : State) (o : ObjName) (p p' : PropName)
    (v : Value) (h : p ≠ p') : (s.writeProperty o p v).store o p' = s.store o p' := by
  simp [State.writeProperty, Function.update_self, Function.update_of_ne h.symm]

@[simp] lemma State.writeProperty_objState (s : State) (o : ObjName) (p : PropName)
    (v : Value) : (s.writeProperty o p v).objState = s.objState := by
  simp [State.writeProperty]

@[simp] lemma State.setObjState_store (s : State) (o : ObjName) (st : ObjState) :
    (s.setObjState o st).store = s.store := by
  simp [State.setObjState]

@[simp] lemma State.setObjState_objState_self (s : State) (o : ObjName) (st : ObjState) :
    (s.setObjState o st).objState o = st := by
  simp [State.setObjState, Function.update_self]

lemma State.setObjState_objState_ne (s : State) (o o' : ObjName) (st : ObjState)
    (h : o ≠ o') : (s.setObjState o st).objState o' = s.objState o' := by
  simp [State.setObjState, Function.update_of_ne h.symm]

/-! ## Mutual Execution Preservation -/

private lemma initProps_cons_eq (P : Program) (fuel : Nat) (s : State) (o : ObjName)
    (prop : PropDecl) (rest : List PropDecl) :
    initProps P fuel s o (prop :: rest) =
      initProps P fuel ((evalInit P fuel s prop.init).1.writeProperty o prop.name
        (evalInit P fuel s prop.init).2) o rest := by simp [initProps]

private lemma evalInit_cons_fst (P : Program) (fuel : Nat) (s : State)
    (o : ObjName) (p : PropName) (rest : List PropAccess) :
    (evalInit P fuel s ((o, p) :: rest)).1 =
      (evalInit P fuel (triggerInit P fuel s o) rest).1 := by
  simp [evalInit]

/-- Combined preservation: execution functions preserve `objState o` for
    non-uninitialized `o`, and preserve `store o` for non-uninitialized `o`. -/
private lemma exec_preserves (P : Program) (fuel : Nat) :
    (∀ s o o', s.objState o ≠ .uninitialized →
      (triggerInit P fuel s o').objState o = s.objState o) ∧
    (∀ s o (accs : List PropAccess), s.objState o ≠ .uninitialized →
      (evalInit P fuel s accs).1.objState o = s.objState o) ∧
    (∀ s o o' props, s.objState o ≠ .uninitialized →
      (initProps P fuel s o' props).objState o = s.objState o) ∧
    (∀ s o o', s.objState o ≠ .uninitialized →
      (triggerInit P fuel s o').store o = s.store o) ∧
    (∀ s o (accs : List PropAccess), s.objState o ≠ .uninitialized →
      (evalInit P fuel s accs).1.store o = s.store o) ∧
    (∀ s o o' props, s.objState o ≠ .uninitialized → o ≠ o' →
      (initProps P fuel s o' props).store o = s.store o) := by
  induction fuel with
  | zero =>
    -- Helper: evalInit at fuel 0 preserves objState
    have eval0_obj : ∀ s o (accs : List PropAccess),
        (evalInit P 0 s accs).1.objState o = s.objState o := by
      intro s o accs; induction accs generalizing s with
      | nil => simp [evalInit]
      | cons acc rest ih => rw [evalInit_cons_fst]; simp [triggerInit]; exact ih _
    -- Helper: evalInit at fuel 0 preserves store
    have eval0_st : ∀ s o (accs : List PropAccess),
        (evalInit P 0 s accs).1.store o = s.store o := by
      intro s o accs; induction accs generalizing s with
      | nil => simp [evalInit]
      | cons acc rest ih => rw [evalInit_cons_fst]; simp [triggerInit]; exact ih _
    refine ⟨fun s o o' _ => ?_, fun s o accs _ => ?_, fun s o o' props hNU => ?_,
            fun s o o' _ => ?_, fun s o accs _ => ?_, fun s o o' props hNU hne => ?_⟩
    · simp [triggerInit]
    · exact eval0_obj s o accs
    · induction props generalizing s with
      | nil => simp [initProps]
      | cons prop rest ih =>
        rw [initProps_cons_eq]
        exact (ih _ (by simp [eval0_obj s o prop.init]; exact hNU)).trans
          (by simp [eval0_obj s o prop.init])
    · simp [triggerInit]
    · exact eval0_st s o accs
    · induction props generalizing s with
      | nil => simp [initProps]
      | cons prop rest ih =>
        rw [initProps_cons_eq]
        exact (ih _ (by simp [eval0_obj s o prop.init]; exact hNU)).trans
          (by rw [State.writeProperty_store_ne_obj _ _ _ _ _ (Ne.symm hne),
                   eval0_st s o prop.init])
  | succ n ih =>
    obtain ⟨ih_tO, ih_eO, ih_iO, ih_tS, ih_eS, ih_iS⟩ := ih
    -- Step 1: triggerInit at n+1 preserves objState
    have trig_obj : ∀ s o o', s.objState o ≠ .uninitialized →
        (triggerInit P (n + 1) s o').objState o = s.objState o := by
      intro s o o' hNU
      simp only [triggerInit]
      split
      · next hUninit =>
        have hne : o' ≠ o := fun h => by subst h; exact hNU hUninit
        have hNU' : (s.setObjState o' .initializing).objState o ≠ .uninitialized := by
          rw [State.setObjState_objState_ne _ _ _ _ hne]; exact hNU
        split
        · -- findObj = none
          rw [State.setObjState_objState_ne _ _ _ _ hne,
              State.setObjState_objState_ne _ _ _ _ hne]
        · -- findObj = some obj
          rw [State.setObjState_objState_ne _ _ _ _ hne, ih_iO _ _ _ _ hNU',
              State.setObjState_objState_ne _ _ _ _ hne]
      · rfl
      · rfl
    -- Step 2: evalInit at n+1 preserves objState
    have eval_obj : ∀ s o (accs : List PropAccess), s.objState o ≠ .uninitialized →
        (evalInit P (n + 1) s accs).1.objState o = s.objState o := by
      intro s o accs hNU
      induction accs generalizing s with
      | nil => simp [evalInit]
      | cons acc rest ih =>
        rw [evalInit_cons_fst]
        exact (ih _ (by rw [trig_obj s o acc.1 hNU]; exact hNU)).trans
          (trig_obj s o acc.1 hNU)
    -- Step 3: initProps at n+1 preserves objState
    have init_obj : ∀ s o o' props, s.objState o ≠ .uninitialized →
        (initProps P (n + 1) s o' props).objState o = s.objState o := by
      intro s o o' props hNU
      induction props generalizing s with
      | nil => simp [initProps]
      | cons prop rest ih =>
        rw [initProps_cons_eq]
        exact (ih _ (by simp [eval_obj s o prop.init hNU]; exact hNU)).trans
          (by simp [eval_obj s o prop.init hNU])
    -- Step 4: triggerInit at n+1 preserves store for non-uninitialized o
    have trig_st : ∀ s o o', s.objState o ≠ .uninitialized →
        (triggerInit P (n + 1) s o').store o = s.store o := by
      intro s o o' hNU
      by_cases heq : o = o'
      · subst heq
        cases h : s.objState o with
        | uninitialized => exact absurd h hNU
        | initializing =>
          have := triggerInit_initializing P (n + 1) s o h; simp [this]
        | initialized =>
          have := triggerInit_initialized P (n + 1) s o h; simp [this]
      · simp only [triggerInit]
        split
        · next hUninit =>
          have hne : o' ≠ o := Ne.symm heq
          have hNU' : (s.setObjState o' .initializing).objState o ≠ .uninitialized := by
            rw [State.setObjState_objState_ne _ _ _ _ hne]; exact hNU
          split
          · simp
          · simp [ih_iS _ _ _ _ hNU' heq]
        · rfl
        · rfl
    -- Step 5: evalInit at n+1 preserves store for non-uninitialized o
    have eval_st : ∀ s o (accs : List PropAccess), s.objState o ≠ .uninitialized →
        (evalInit P (n + 1) s accs).1.store o = s.store o := by
      intro s o accs hNU
      induction accs generalizing s with
      | nil => simp [evalInit]
      | cons acc rest ih =>
        rw [evalInit_cons_fst]
        exact (ih _ (by rw [trig_obj s o acc.1 hNU]; exact hNU)).trans
          (trig_st s o acc.1 hNU)
    -- Step 6: initProps at n+1 preserves store for non-uninitialized o ≠ o'
    have init_st : ∀ s o o' props, s.objState o ≠ .uninitialized → o ≠ o' →
        (initProps P (n + 1) s o' props).store o = s.store o := by
      intro s o o' props hNU hne
      induction props generalizing s with
      | nil => simp [initProps]
      | cons prop rest ih =>
        rw [initProps_cons_eq]
        exact (ih _ (by simp [eval_obj s o prop.init hNU]; exact hNU)).trans
          (by rw [State.writeProperty_store_ne_obj _ _ _ _ _ (Ne.symm hne),
                   eval_st s o prop.init hNU])
    exact ⟨trig_obj, eval_obj, init_obj, trig_st, eval_st, init_st⟩

private lemma exec_preserves_not_initializing (P : Program) (fuel : Nat) :
    (∀ s o o', s.objState o ≠ .initializing →
      (triggerInit P fuel s o').objState o ≠ .initializing) ∧
    (∀ s o (accs : List PropAccess), s.objState o ≠ .initializing →
      (evalInit P fuel s accs).1.objState o ≠ .initializing) ∧
    (∀ s o o' props, s.objState o ≠ .initializing →
      (initProps P fuel s o' props).objState o ≠ .initializing) := by
  induction fuel with
  | zero =>
    -- Helper: evalInit at fuel 0 preserves objState
    have eval0_obj : ∀ s o (accs : List PropAccess),
        (evalInit P 0 s accs).1.objState o = s.objState o := by
      intro s o accs; induction accs generalizing s with
      | nil => simp [evalInit]
      | cons acc rest ih => rw [evalInit_cons_fst]; simp [triggerInit]; exact ih _
    refine ⟨fun s o o' h => ?_, fun s o accs h => ?_, fun s o o' props h => ?_⟩
    · simp [triggerInit]; exact h
    · rw [eval0_obj]; exact h
    · induction props generalizing s with
      | nil => simp [initProps]; exact h
      | cons prop rest ih =>
        rw [initProps_cons_eq]
        exact ih _ (by rw [State.writeProperty_objState, eval0_obj]; exact h)
  | succ n ih =>
    obtain ⟨ih_trig, ih_eval, ih_init⟩ := ih
    have trig_ni : ∀ s o o', s.objState o ≠ .initializing →
        (triggerInit P (n + 1) s o').objState o ≠ .initializing := by
      intro s o o' hNI
      simp only [triggerInit]
      split
      · next hUninit =>
        by_cases heq : o = o'
        · -- o = o': result is (...).setObjState o' .initialized
          subst heq
          split
          · simp [State.setObjState_objState_self]
          · simp [State.setObjState_objState_self]
        · -- o ≠ o': o's state is preserved through init
          have hne : o' ≠ o := Ne.symm heq
          have hNI' : (s.setObjState o' .initializing).objState o ≠ .initializing := by
            rw [State.setObjState_objState_ne _ _ _ _ hne]; exact hNI
          split
          · rw [State.setObjState_objState_ne _ _ _ _ hne]; exact hNI'
          · next obj _ =>
            rw [State.setObjState_objState_ne _ _ _ _ hne]
            exact ih_init _ _ _ _ hNI'
      · exact hNI
      · exact hNI
    have eval_ni : ∀ s o (accs : List PropAccess), s.objState o ≠ .initializing →
        (evalInit P (n + 1) s accs).1.objState o ≠ .initializing := by
      intro s o accs hNI
      induction accs generalizing s with
      | nil => simp [evalInit]; exact hNI
      | cons acc rest ih =>
        rw [evalInit_cons_fst]
        exact ih _ (trig_ni s o acc.1 hNI)
    have init_ni : ∀ s o o' props, s.objState o ≠ .initializing →
        (initProps P (n + 1) s o' props).objState o ≠ .initializing := by
      intro s o o' props hNI
      induction props generalizing s with
      | nil => simp [initProps]; exact hNI
      | cons prop rest ih =>
        rw [initProps_cons_eq]
        exact ih _ (by rw [State.writeProperty_objState]; exact eval_ni s o prop.init hNI)
    exact ⟨trig_ni, eval_ni, init_ni⟩

-- Convenience extractors
lemma triggerInit_not_initializing (P : Program) (fuel : Nat)
    (s : State) (o o' : ObjName) (h : s.objState o ≠ .initializing) :
    (triggerInit P fuel s o').objState o ≠ .initializing :=
  (exec_preserves_not_initializing P fuel).1 s o o' h

lemma evalInit_not_initializing (P : Program) (fuel : Nat)
    (s : State) (o : ObjName) (accs : List PropAccess)
    (h : s.objState o ≠ .initializing) :
    (evalInit P fuel s accs).1.objState o ≠ .initializing :=
  (exec_preserves_not_initializing P fuel).2.1 s o accs h

lemma initProps_not_initializing (P : Program) (fuel : Nat)
    (s : State) (o o' : ObjName) (props : List PropDecl)
    (h : s.objState o ≠ .initializing) :
    (initProps P fuel s o' props).objState o ≠ .initializing :=
  (exec_preserves_not_initializing P fuel).2.2 s o o' props h

lemma triggerInit_preserves_objState (P : Program) (fuel : Nat)
    (s : State) (o o' : ObjName) (h : s.objState o ≠ .uninitialized) :
    (triggerInit P fuel s o').objState o = s.objState o :=
  (exec_preserves P fuel).1 s o o' h

lemma evalInit_preserves_objState (P : Program) (fuel : Nat)
    (s : State) (o : ObjName) (accs : List PropAccess)
    (h : s.objState o ≠ .uninitialized) :
    (evalInit P fuel s accs).1.objState o = s.objState o :=
  (exec_preserves P fuel).2.1 s o accs h

lemma triggerInit_preserves_store (P : Program) (fuel : Nat)
    (s : State) (o o' : ObjName) (h : s.objState o ≠ .uninitialized) :
    (triggerInit P fuel s o').store o = s.store o :=
  (exec_preserves P fuel).2.2.2.1 s o o' h

lemma evalInit_preserves_store (P : Program) (fuel : Nat)
    (s : State) (o : ObjName) (accs : List PropAccess)
    (h : s.objState o ≠ .uninitialized) :
    (evalInit P fuel s accs).1.store o = s.store o :=
  (exec_preserves P fuel).2.2.2.2.1 s o accs h

/-! ## initProps Writes All Properties -/

/-- `initProps` never erases a property that was already written. -/
private lemma initProps_store_ne_none (P : Program) (fuel : Nat)
    (s : State) (o : ObjName) (props : List PropDecl) (p : PropName)
    (hNU : s.objState o ≠ .uninitialized)
    (hSome : s.store o p ≠ none) :
    (initProps P fuel s o props).store o p ≠ none := by
  induction props generalizing s with
  | nil => simp [initProps]; exact hSome
  | cons hd rest ih =>
    rw [initProps_cons_eq]
    have hNU' : ((evalInit P fuel s hd.init).1.writeProperty o hd.name
        (evalInit P fuel s hd.init).2).objState o ≠ .uninitialized := by
      simp [evalInit_preserves_objState P fuel s o hd.init hNU]; exact hNU
    apply ih _ hNU'
    by_cases heq : p = hd.name
    · subst heq; simp
    · rw [State.writeProperty_store_ne_prop _ _ _ _ _ (Ne.symm heq),
          congrFun (evalInit_preserves_store P fuel s o hd.init hNU) p]
      exact hSome

/-- After `initProps`, each property in the list has been written to `store`. -/
private lemma initProps_writes_all (P : Program) (fuel : Nat)
    (s : State) (o : ObjName) (props : List PropDecl)
    (hNU : s.objState o ≠ .uninitialized)
    (prop : PropDecl) (hProp : prop ∈ props) :
    (initProps P fuel s o props).store o prop.name ≠ none := by
  induction props generalizing s with
  | nil => simp at hProp
  | cons hd rest ih =>
    rw [initProps_cons_eq]
    have hNU' : ((evalInit P fuel s hd.init).1.writeProperty o hd.name
        (evalInit P fuel s hd.init).2).objState o ≠ .uninitialized := by
      simp [evalInit_preserves_objState P fuel s o hd.init hNU]; exact hNU
    rcases List.mem_cons.mp hProp with rfl | hIn
    · -- prop = hd: we just wrote prop.name, show it persists through rest
      exact initProps_store_ne_none P fuel _ o rest prop.name hNU' (by simp)
    · exact ih _ hNU' hIn

/-- After `triggerInit` on an uninitialized object, all its properties are written. -/
lemma triggerInit_writes_all (P : Program) (fuel : Nat)
    (s : State) (o : ObjName) (obj : ObjDecl)
    (hUninit : s.objState o = .uninitialized) (hFind : P.findObj o = some obj)
    (prop : PropDecl) (hProp : prop ∈ obj.props) :
    (triggerInit P (fuel + 1) s o).store o prop.name ≠ none := by
  simp only [triggerInit, hUninit, hFind, State.setObjState_store]
  exact initProps_writes_all P fuel _ o obj.props (by simp) prop hProp

end TAPL.StaticInit
