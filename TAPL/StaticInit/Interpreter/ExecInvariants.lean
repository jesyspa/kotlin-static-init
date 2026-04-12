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
    (∀ s o o' nextIdx props, s.initState o ≠ .uninitialized →
      (initProps P fuel s o' nextIdx props).initState o = s.initState o) := by
  sorry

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
    (h : s.initState o ≠ .uninitialized) :
    (initProps P fuel s o' nextIdx props).initState o = s.initState o :=
  (exec_preserves P fuel).2.2 s o o' nextIdx props h

end TAPL.StaticInit
