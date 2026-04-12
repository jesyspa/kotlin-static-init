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
  sorry

private lemma exec_preserves_not_initializing (P : Program) (fuel : Nat) :
    (∀ s o o', s.objState o ≠ .initializing →
      (triggerInit P fuel s o').objState o ≠ .initializing) ∧
    (∀ s o (accs : List PropAccess), s.objState o ≠ .initializing →
      (evalInit P fuel s accs).1.objState o ≠ .initializing) ∧
    (∀ s o o' nextIdx props, s.objState o ≠ .initializing →
      (initProps P fuel s o' nextIdx props).objState o ≠ .initializing) := by
  sorry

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
  sorry

/-- After `initProps` starting at index `startIdx`, each property index in
    `[startIdx, startIdx + props.length)` has been written to `store`. -/
private lemma initProps_writes_all (P : Program) (fuel : Nat)
    (s : State) (o : Nat) (startIdx : Nat) (props : List PropDecl)
    (hNU : s.objState o ≠ .uninitialized)
    (k : Nat) (hk : k < props.length) :
    (initProps P fuel s o startIdx props).store o (startIdx + k) ≠ none := by
  sorry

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
