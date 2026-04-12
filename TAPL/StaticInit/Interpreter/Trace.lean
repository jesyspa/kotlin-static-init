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
    (evalInitT P fuel s accs).1 = evalInit P fuel s accs := by
  simp [evalInit]

theorem initPropsT_state (P : Program) (fuel : Nat) (s : State) (o : Nat)
    (nextIdx : Nat) (props : List PropDecl) :
    (initPropsT P fuel s o nextIdx props).1 = initProps P fuel s o nextIdx props := by
  simp [initProps]

/-! ## Key Trace Lemmas -/

/-- Every `beginInit` in a `triggerInitT` trace corresponds to an object that was
    `uninitialized` at the start. -/
private theorem beginInit_uninit_ind (P : Program) (fuel : Nat) :
    (∀ s o o', .beginInit o' ∈ (triggerInitT P fuel s o).2 →
      s.initState o' = .uninitialized) ∧
    (∀ s (accs : List PropAccess) o', .beginInit o' ∈ (evalInitT P fuel s accs).2 →
      s.initState o' = .uninitialized) ∧
    (∀ s o nextIdx (props : List PropDecl) o',
      .beginInit o' ∈ (initPropsT P fuel s o nextIdx props).2 →
      s.initState o' = .uninitialized) := by
  induction fuel with
  | zero =>
    have h_eval : ∀ s (accs : List PropAccess) o',
        .beginInit o' ∈ (evalInitT P 0 s accs).2 → s.initState o' = .uninitialized := by
      intro s accs o'
      induction accs generalizing s with
      | nil => simp [evalInitT]
      | cons a rest ih =>
        unfold evalInitT; simp [triggerInitT]
        intro h; rcases h with h | h
        · split at h <;> cases h
        · exact ih _ h
    have h_evalT_fst : ∀ s (accs : List PropAccess), (evalInitT P 0 s accs).1 = s := by
      intro s accs; show evalInit P 0 s accs = s
      induction accs generalizing s with
      | nil => simp [evalInit, evalInitT]
      | cons a rest ih => rw [evalInit_cons_eq]; simp [triggerInit, triggerInitT]; exact ih s
    refine ⟨fun s o o' h => by simp [triggerInitT] at h, h_eval, ?_⟩
    intro s o nextIdx props o'
    induction props generalizing s nextIdx with
    | nil => simp [initPropsT]
    | cons prop rest ih =>
      unfold initPropsT
      simp only [List.mem_append]
      intro h
      rcases h with h | h
      · exact h_eval s prop.init o' h
      · have h_ih := ih _ _ h
        rw [h_evalT_fst] at h_ih
        by_cases heq : o' = o
        · subst heq; simp at h_ih
        · rwa [State.advanceInit_ne s o o' nextIdx (Ne.symm heq)] at h_ih
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    -- Part 1: triggerInitT
    have ht : ∀ s o o', .beginInit o' ∈ (triggerInitT P (n + 1) s o).2 →
        s.initState o' = .uninitialized := by
      intro s o o' h
      simp only [triggerInitT] at h
      split at h
      · rename_i hUninit
        simp at h
        rcases h with rfl | h
        · exact hUninit
        · split at h
          · simp at h
          · rename_i obj
            have h3 := ih3 (s.beginInit o) o 0 _ o' h
            by_cases heq : o' = o
            · subst heq; simp at h3
            · rwa [State.beginInit_ne s o o' (Ne.symm heq)] at h3
      · simp at h
    -- Part 2: evalInitT
    have he : ∀ s (accs : List PropAccess) o',
        .beginInit o' ∈ (evalInitT P (n + 1) s accs).2 →
        s.initState o' = .uninitialized := by
      intro s accs o' h
      induction accs generalizing s with
      | nil => simp [evalInitT] at h
      | cons a rest ih_list =>
        obtain ⟨o_acc, p_acc⟩ := a
        unfold evalInitT at h
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with (h | h) | h
        · exact ht s o_acc o' h
        · split at h <;> cases h
        · by_contra h_ne
          have h_ih := ih_list _ h
          rw [triggerInitT_state] at h_ih
          rw [triggerInit_preserves_initState P (n + 1) s o' o_acc h_ne] at h_ih
          exact h_ne h_ih
    -- Part 3: initPropsT
    have hi : ∀ s o nextIdx (props : List PropDecl) o',
        .beginInit o' ∈ (initPropsT P (n + 1) s o nextIdx props).2 →
        s.initState o' = .uninitialized := by
      intro s o nextIdx props o' h
      induction props generalizing s nextIdx with
      | nil => simp [initPropsT] at h
      | cons prop rest ih_list =>
        simp only [initPropsT, List.mem_append] at h
        rcases h with h | h
        · exact he s prop.init o' h
        · by_contra h_ne
          have h_ih := ih_list _ _ h
          rw [evalInitT_state] at h_ih
          by_cases heq : o' = o
          · subst heq; simp at h_ih
          · rw [State.advanceInit_ne _ o o' nextIdx (Ne.symm heq),
                evalInit_preserves_initState P (n + 1) s o' prop.init h_ne] at h_ih
            exact h_ne h_ih
    exact ⟨ht, he, hi⟩

theorem beginInit_was_uninitialized (P : Program) (fuel : Nat) (s : State) (o : Nat)
    (o' : Nat)
    (h_begin : .beginInit o' ∈ (triggerInitT P fuel s o).2) :
    s.initState o' = .uninitialized :=
  (beginInit_uninit_ind P fuel).1 s o o' h_begin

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
      (o, p) ∈ (evalInitT P fuel s accs).2.poisonReads →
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
      .beginInit o ∈ (evalInitT P fuel s accs).2 →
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
