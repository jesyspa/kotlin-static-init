/-
# Static Initialization Analysis — Trace Lemmas

Properties of execution traces produced by the fuel-based interpreter.

The trace types and interpreter are in `Interpreter/Interpreter.lean`.
-/
import TAPL.StaticInit.Interpreter.ExecInvariants
import TAPL.StaticInit.Graph.TriggerCycleBridge

namespace TAPL.StaticInit

instance : Inhabited PropDecl := ⟨{ init := [] }⟩

/-! ## Agreement with Untraced Evaluation

The untraced wrappers are defined as projections of the traced versions,
so agreement is definitional. -/

theorem triggerInitT_state (P : Program) (fuel : Nat) (s : State) (o : Nat) :
    (triggerInitT P fuel s o).1 = triggerInit P fuel s o := by
  simp [triggerInit]

theorem evalInitT_state (P : Program) (fuel : Nat) (s : State)
    (accs : List PropAccess) :
    (evalInitT P fuel s accs).1 = (evalInit P fuel s accs).1 := by
  simp [evalInit]

theorem evalInitT_value (P : Program) (fuel : Nat) (s : State)
    (accs : List PropAccess) :
    (evalInitT P fuel s accs).2.1 = (evalInit P fuel s accs).2 := by
  simp [evalInit]

theorem initPropsT_state (P : Program) (fuel : Nat) (s : State) (o : Nat)
    (nextIdx : Nat) (props : List PropDecl) :
    (initPropsT P fuel s o nextIdx props).1 = initProps P fuel s o nextIdx props := by
  simp [initProps]

/-! ## Key Trace Lemmas -/

/-- Helper: `beginInit o'` in an `evalInitT` trace implies `o'` was uninitialized,
    assuming the same holds for `triggerInitT` at the same fuel level. -/
private lemma evalInitT_beginInit_of_triggerInitT (P : Program) (fuel : Nat)
    (h_trig : ∀ s o o', .beginInit o' ∈ (triggerInitT P fuel s o).2 →
      s.objState o' = .uninitialized)
    (s : State) (accs : List PropAccess) (o' : Nat)
    (h : .beginInit o' ∈ (evalInitT P fuel s accs).2.2) :
    s.objState o' = .uninitialized := by
  induction accs generalizing s with
  | nil => simp [evalInitT] at h
  | cons a rest ih =>
    obtain ⟨ot, pt⟩ := a
    simp only [evalInitT] at h
    -- The trace is: triggerTrace ++ [readEvt] ++ restTrace
    rw [List.mem_append, List.mem_append] at h
    cases h with
    | inl h =>
      cases h with
      | inl h => exact h_trig s ot o' h
      | inr h =>
        simp only [List.mem_singleton] at h
        split at h <;> simp at h
    | inr h =>
      -- o' was uninitialized in the post-trigger state
      have h_mid := ih (triggerInitT P fuel s ot).1 h
      by_cases hNU : s.objState o' ≠ .uninitialized
      · rw [triggerInitT_state] at h_mid
        rw [triggerInit_preserves_objState P fuel s o' ot hNU] at h_mid
        exact absurd h_mid hNU
      · push_neg at hNU; exact hNU

/-- Helper: `beginInit o'` in an `initPropsT` trace implies `o'` was uninitialized,
    assuming the same holds for `evalInitT` at the same fuel level. -/
private lemma initPropsT_beginInit_of_evalInitT (P : Program) (fuel : Nat)
    (h_eval : ∀ s accs o', .beginInit o' ∈ (evalInitT P fuel s accs).2.2 →
      s.objState o' = .uninitialized)
    (s : State) (o : Nat) (ni : Nat) (props : List PropDecl) (o' : Nat)
    (h : .beginInit o' ∈ (initPropsT P fuel s o ni props).2) :
    s.objState o' = .uninitialized := by
  induction props generalizing s ni with
  | nil => simp [initPropsT] at h
  | cons prop rem ih =>
    simp only [initPropsT] at h
    -- The trace is: evalTrace ++ restTrace
    rw [List.mem_append] at h
    rcases h with h | h
    · exact h_eval s prop.init o' h
    · -- o' in rest trace: by IH, o' was uninitialized in the write-state
      have h_write := ih _ _ h
      simp only [State.writeProperty_objState] at h_write
      -- The write state's objState is evalInit's output objState
      by_cases hNU : s.objState o' ≠ .uninitialized
      · rw [evalInitT_state, evalInit_preserves_objState P fuel s o' prop.init hNU] at h_write
        exact absurd h_write hNU
      · push_neg at hNU; exact hNU

/-- `triggerInitT_beginInit` at all fuel levels by induction, lifting to
    `evalInitT` and `initPropsT` via the helpers above. -/
private theorem triggerInitT_beginInit_ind (P : Program) (fuel : Nat) :
    ∀ s o o', .beginInit o' ∈ (triggerInitT P fuel s o).2 →
      s.objState o' = .uninitialized := by
  induction fuel with
  | zero => intro s o o' h; simp [triggerInitT] at h
  | succ n ih =>
    intro s o o' h
    simp only [triggerInitT] at h
    split at h
    · -- uninitialized case
      rename_i hU
      rw [List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton] at h
      rcases h with (h | h) | h
      · cases h; exact hU
      · -- o' in initTrace (at fuel n)
        split at h
        · simp at h
        · rename_i obj _
          have := initPropsT_beginInit_of_evalInitT P n
            (evalInitT_beginInit_of_triggerInitT P n ih)
            (s.setObjState o .initializing) o 0 obj.props o' h
          by_cases hEq : o = o'
          · subst hEq; simp [State.setObjState_objState_self] at this
          · rwa [State.setObjState_objState_ne _ _ _ _ hEq] at this
      · exact absurd h StepEvent.noConfusion
    · -- not uninitialized: trace is [triggerSkip]
      simp at h

/-- Every `beginInit` in a `triggerInitT` trace corresponds to an object that was
    `uninitialized` at the start. -/
theorem beginInit_was_uninitialized (P : Program) (fuel : Nat) (s : State) (o : Nat)
    (o' : Nat)
    (h_begin : .beginInit o' ∈ (triggerInitT P fuel s o).2) :
    s.objState o' = .uninitialized :=
  triggerInitT_beginInit_ind P fuel s o o' h_begin

/-- `poisonReads` distributes over append. -/
private lemma poisonReads_append (tr₁ tr₂ : Trace) :
    (tr₁ ++ tr₂).poisonReads = tr₁.poisonReads ++ tr₂.poisonReads := by
  simp [Trace.poisonReads, List.filterMap_append]

/-- The main mutual induction: if a poison read of `(o, p)` appears in a trace
    produced by `triggerInitT` / `evalInitT` / `initPropsT`, then there exists
    a property `ok[qk]` that accesses `(o, p)`, and the trigger chain from the
    enclosing object to `ok` gives `transitivelyTriggers` (or `ok` is the
    enclosing object itself). -/
private theorem poisonRead_source_ind (P : Program) (fuel : Nat) :
    -- Part 1: triggerInitT
    (∀ s o' o p, (o, p) ∈ (triggerInitT P fuel s o').2.poisonReads →
      ∃ (ok : Nat) (qk : Nat), (∃ (obj : ObjDecl), P[ok]? = some obj ∧
        ∃ (pd : PropDecl), obj.props[qk]? = some pd ∧
        (o, p) ∈ pd.init) ∧
      (ok = o' ∨ transitivelyTriggers P o' ok)) ∧
    -- Part 2: evalInitT (called during init of oCtx[propCtx])
    (∀ s accs o p oCtx (objCtx : ObjDecl) (propIdx : Nat) (propCtx : PropDecl),
      P[oCtx]? = some objCtx → objCtx.props[propIdx]? = some propCtx →
      accs = propCtx.init →
      (o, p) ∈ (evalInitT P fuel s accs).2.2.poisonReads →
      ∃ (ok : Nat) (qk : Nat), (∃ (obj : ObjDecl), P[ok]? = some obj ∧
        ∃ (pd : PropDecl), obj.props[qk]? = some pd ∧
        (o, p) ∈ pd.init) ∧
      (ok = oCtx ∨ transitivelyTriggers P oCtx ok)) ∧
    -- Part 3: initPropsT (called during init of oCtx with remaining props)
    (∀ s oCtx nextIdx props o p (objCtx : ObjDecl),
      P[oCtx]? = some objCtx →
      (∀ k, k < props.length → ∃ (pd : PropDecl),
        objCtx.props[nextIdx + k]? = some pd ∧ pd = props[k]!) →
      (o, p) ∈ (initPropsT P fuel s oCtx nextIdx props).2.poisonReads →
      ∃ (ok : Nat) (qk : Nat), (∃ (obj : ObjDecl), P[ok]? = some obj ∧
        ∃ (pd : PropDecl), obj.props[qk]? = some pd ∧
        (o, p) ∈ pd.init) ∧
      (ok = oCtx ∨ transitivelyTriggers P oCtx ok)) := by
  sorry

/-! ## beginInit Source Tracking -/

private theorem beginInit_source_ind (P : Program) (fuel : Nat) :
    -- Part 1: triggerInitT
    (∀ s o_root o, .beginInit o ∈ (triggerInitT P fuel s o_root).2 →
      o = o_root ∨ transitivelyTriggers P o_root o) ∧
    -- Part 2: evalInitT (during init of oCtx[propCtx])
    (∀ s accs o oCtx (objCtx : ObjDecl) (propIdx : Nat) (propCtx : PropDecl),
      P[oCtx]? = some objCtx → objCtx.props[propIdx]? = some propCtx →
      accs = propCtx.init →
      .beginInit o ∈ (evalInitT P fuel s accs).2.2 →
      o = oCtx ∨ transitivelyTriggers P oCtx o) ∧
    -- Part 3: initPropsT
    (∀ s oCtx nextIdx props o (objCtx : ObjDecl),
      P[oCtx]? = some objCtx →
      (∀ k, k < props.length → ∃ (pd : PropDecl),
        objCtx.props[nextIdx + k]? = some pd ∧ pd = props[k]!) →
      .beginInit o ∈ (initPropsT P fuel s oCtx nextIdx props).2 →
      o = oCtx ∨ transitivelyTriggers P oCtx o) := by
  sorry

end TAPL.StaticInit
