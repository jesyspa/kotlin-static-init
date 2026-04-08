/-
# Static Initialization Analysis — Trace Agreement

Proves that the traced fuel-based interpreter (`evalInitT`, `triggerInitT`,
`initPropsT`) computes the same states and values as the untraced version.

The trace types and interpreter are in `Interpreter.lean`.
-/
import TAPL.StaticInit.ExecInvariants
import TAPL.StaticInit.TriggerCycleBridge

namespace TAPL.StaticInit

/-! ## Agreement with Untraced Evaluation

The traced functions compute the same states and values as the originals. -/

/-- Helper: evalInitT agrees with evalInit for any fuel, proved by induction on accs.
    This is factored out because the mutual induction on fuel only needs it for
    triggerInit and initProps; evalInit agreement follows from triggerInit agreement. -/
private lemma evalInitT_agree_of_triggerInitT
    (htrig : ∀ s o, (triggerInitT P fuel s o).1 = triggerInit P fuel s o)
    (s : State) (accs : List PropAccess) :
    (evalInitT P fuel s accs).1 = (evalInit P fuel s accs).1 ∧
    (evalInitT P fuel s accs).2.1 = (evalInit P fuel s accs).2 := by
  induction accs generalizing s with
  | nil => simp [evalInitT, evalInit]
  | cons acc rest ih =>
    obtain ⟨oa, pa⟩ := acc
    simp only [evalInitT, evalInit]
    have hts := htrig s oa
    constructor
    · -- state agreement
      show (evalInitT P fuel (triggerInitT P fuel s oa).1 rest).1 =
        (evalInit P fuel (triggerInit P fuel s oa) rest).1
      rw [hts]; exact (ih _).1
    · -- value agreement
      show (match (match (triggerInitT P fuel s oa).1.store oa pa with
              | some v => v | none => Value.poison),
            (evalInitT P fuel (triggerInitT P fuel s oa).1 rest).2.1 with
          | Value.poison, _ => Value.poison | _, Value.poison => Value.poison
          | Value.proper, Value.proper => Value.proper) =
        (match (match (triggerInit P fuel s oa).store oa pa with
              | some v => v | none => Value.poison),
            (evalInit P fuel (triggerInit P fuel s oa) rest).2 with
          | Value.poison, _ => Value.poison | _, Value.poison => Value.poison
          | Value.proper, Value.proper => Value.proper)
      rw [hts, (ih _).2]

/-- The three agreement lemmas, proved by mutual induction on fuel. -/
private theorem agree_ind (P : Program) (fuel : Nat) :
    (∀ s o, (triggerInitT P fuel s o).1 = triggerInit P fuel s o) ∧
    (∀ s accs, (evalInitT P fuel s accs).1 = (evalInit P fuel s accs).1 ∧
               (evalInitT P fuel s accs).2.1 = (evalInit P fuel s accs).2) ∧
    (∀ s o props, (initPropsT P fuel s o props).1 = initProps P fuel s o props) := by
  induction fuel with
  | zero =>
    have htrig : ∀ s o, (triggerInitT P 0 s o).1 = triggerInit P 0 s o := by
      intro s o; simp [triggerInitT, triggerInit]
    have heval := fun s accs => evalInitT_agree_of_triggerInitT htrig s accs
    refine ⟨htrig, heval, fun s o props => ?_⟩
    induction props generalizing s with
    | nil => simp [initPropsT, initProps]
    | cons prop rest ih =>
      simp only [initPropsT, initProps]
      have ⟨h1, h2⟩ := heval s prop.init
      rw [h1, h2]
      exact ih _
  | succ n ih =>
    obtain ⟨ih_trig, ih_eval, ih_init⟩ := ih
    have htrig : ∀ s o, (triggerInitT P (n+1) s o).1 = triggerInit P (n+1) s o := by
      intro s o
      simp only [triggerInitT, triggerInit]
      cases s.objState o with
      | initializing => rfl
      | initialized => rfl
      | uninitialized =>
        simp
        cases P.findObj o with
        | none => rfl
        | some obj => rw [ih_init]
    have heval := fun s accs => evalInitT_agree_of_triggerInitT htrig s accs
    have hinit : ∀ s o props,
        (initPropsT P (n+1) s o props).1 = initProps P (n+1) s o props := by
      intro s o props
      induction props generalizing s with
      | nil => simp [initPropsT, initProps]
      | cons prop rest ih_props =>
        simp only [initPropsT, initProps]
        have ⟨h1, h2⟩ := heval s prop.init
        rw [h1, h2]
        exact ih_props _
    exact ⟨htrig, heval, hinit⟩

theorem triggerInitT_state (P : Program) (fuel : Nat) (s : State) (o : ObjName) :
    (triggerInitT P fuel s o).1 = triggerInit P fuel s o :=
  (agree_ind P fuel).1 s o

theorem evalInitT_state (P : Program) (fuel : Nat) (s : State)
    (accs : List PropAccess) :
    (evalInitT P fuel s accs).1 = (evalInit P fuel s accs).1 :=
  ((agree_ind P fuel).2.1 s accs).1

theorem evalInitT_value (P : Program) (fuel : Nat) (s : State)
    (accs : List PropAccess) :
    (evalInitT P fuel s accs).2.1 = (evalInit P fuel s accs).2 :=
  ((agree_ind P fuel).2.1 s accs).2

theorem initPropsT_state (P : Program) (fuel : Nat) (s : State) (o : ObjName)
    (props : List PropDecl) :
    (initPropsT P fuel s o props).1 = initProps P fuel s o props :=
  (agree_ind P fuel).2.2 s o props

/-! ## Key Trace Lemmas

These connect trace structure to execution invariants and graph structure. -/

/-- **`beginInit` events correspond to uninitialized objects.**
    Proved via the contrapositive: if `s.objState o' ≠ .uninitialized`, then
    `.beginInit o'` cannot appear in any trace starting from `s`. -/
private theorem no_beginInit_ind (P : Program) (fuel : Nat) :
    (∀ s o o', s.objState o' ≠ .uninitialized →
      .beginInit o' ∉ (triggerInitT P fuel s o).2) ∧
    (∀ s accs o', s.objState o' ≠ .uninitialized →
      .beginInit o' ∉ (evalInitT P fuel s accs).2.2) ∧
    (∀ s o props o', s.objState o' ≠ .uninitialized →
      .beginInit o' ∉ (initPropsT P fuel s o props).2) := by
  induction fuel with
  | zero =>
    have heval0 : ∀ s accs o', s.objState o' ≠ .uninitialized →
        .beginInit o' ∉ (evalInitT P 0 s accs).2.2 := by
      intro s accs o' hNU
      induction accs generalizing s with
      | nil => simp [evalInitT]
      | cons acc rest ih =>
        obtain ⟨oa, pa⟩ := acc
        simp only [evalInitT, triggerInitT]
        intro h
        rw [List.mem_append, List.mem_append] at h
        rcases h with (hNil | hEvt) | hRest
        · simp at hNil
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hEvt
          cases hst : s.store oa pa <;> simp_all
        · exact ih s hNU hRest
    refine ⟨fun s o o' _ h => ?_, heval0, fun s o props o' hNU h => ?_⟩
    · simp only [triggerInitT] at h; cases s.objState o <;> simp_all
    · induction props generalizing s with
      | nil => simp [initPropsT] at h
      | cons prop rest ih =>
        simp only [initPropsT] at h
        rcases List.mem_append.mp h with hLeft | hRight
        · exact heval0 s prop.init o' hNU hLeft
        · have hNU' : ((evalInitT P 0 s prop.init).1.writeProperty o prop.name
              (evalInitT P 0 s prop.init).2.1).objState o' ≠ .uninitialized := by
            rw [State.writeProperty_objState, evalInitT_state]
            rw [evalInit_preserves_objState P 0 s o' prop.init hNU]; exact hNU
          exact ih _ hNU' hRight
  | succ n ih =>
    obtain ⟨ih_trig, ih_eval, ih_init⟩ := ih
    have htrig : ∀ s o o', s.objState o' ≠ .uninitialized →
        .beginInit o' ∉ (triggerInitT P (n+1) s o).2 := by
      intro s o o' hNU h
      simp only [triggerInitT] at h
      split at h
      · next hUninit =>
        have hne : o ≠ o' := fun h => hNU (h ▸ hUninit)
        have hNU' : (s.setObjState o .initializing).objState o' ≠ .uninitialized := by
          rw [State.setObjState_objState_ne _ _ _ _ hne]; exact hNU
        split at h
        · simp at h
          exact hNU (h ▸ hUninit)
        · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h
          rcases h with (heq | hInit) | heq
          · injection heq with heq; exact absurd (heq ▸ hUninit) hNU
          · exact ih_init _ _ _ _ hNU' hInit
          · simp at heq
      · simp at h
    have heval : ∀ s accs o', s.objState o' ≠ .uninitialized →
        .beginInit o' ∉ (evalInitT P (n+1) s accs).2.2 := by
      intro s accs o' hNU
      induction accs generalizing s with
      | nil => simp [evalInitT]
      | cons acc rest ih_accs =>
        obtain ⟨oa, pa⟩ := acc
        simp only [evalInitT]
        intro h
        rw [List.mem_append, List.mem_append] at h
        rcases h with (hTrig | hEvt) | hRest
        · exact htrig s oa o' hNU hTrig
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hEvt
          cases hst : (triggerInitT P (n+1) s oa).1.store oa pa <;> simp_all
        · have hNU' : (triggerInitT P (n + 1) s oa).1.objState o' ≠ .uninitialized := by
            rw [triggerInitT_state, triggerInit_preserves_objState P (n+1) s o' oa hNU]
            exact hNU
          exact ih_accs _ hNU' hRest
    have hinit : ∀ s o props o', s.objState o' ≠ .uninitialized →
        .beginInit o' ∉ (initPropsT P (n+1) s o props).2 := by
      intro s o props o' hNU h
      induction props generalizing s with
      | nil => simp [initPropsT] at h
      | cons prop rest ih_props =>
        simp only [initPropsT] at h
        rcases List.mem_append.mp h with hLeft | hRight
        · exact heval s prop.init o' hNU hLeft
        · have hNU' : ((evalInitT P (n+1) s prop.init).1.writeProperty o prop.name
              (evalInitT P (n+1) s prop.init).2.1).objState o' ≠ .uninitialized := by
            simp only [State.writeProperty_objState, evalInitT_state]
            rw [evalInit_preserves_objState P (n+1) s o' prop.init hNU]; exact hNU
          exact ih_props _ hNU' hRight
    exact ⟨htrig, heval, hinit⟩

/-- Every `beginInit` in a `triggerInitT` trace corresponds to an object that was
    `uninitialized` at the start. -/
theorem beginInit_was_uninitialized (P : Program) (fuel : Nat) (s : State) (o : ObjName)
    (o' : ObjName)
    (h_begin : .beginInit o' ∈ (triggerInitT P fuel s o).2) :
    s.objState o' = .uninitialized := by
  by_contra h
  exact (no_beginInit_ind P fuel).1 s o o' h h_begin

/-- Membership in `defaultReads` of a single read event. -/
private lemma mem_defaultReads_defaultRead {o : ObjName} {p : PropName}
    {oa : ObjName} {pa : PropName} :
    (o, p) ∈ Trace.defaultReads [.defaultRead oa pa] ↔ o = oa ∧ p = pa := by
  simp [Trace.defaultReads]

/-- `defaultReads` distributes over append. -/
private lemma defaultReads_append (tr₁ tr₂ : Trace) :
    (tr₁ ++ tr₂).defaultReads = tr₁.defaultReads ++ tr₂.defaultReads := by
  simp [Trace.defaultReads, List.filterMap_append]

/-- `findObj` returning `some obj` means `obj ∈ P` and `obj.name = o`. -/
private lemma findObj_spec {P : Program} {o : ObjName} {obj : ObjDecl}
    (h : P.findObj o = some obj) : obj ∈ P ∧ obj.name = o := by
  constructor
  · exact List.mem_of_find?_eq_some h
  · have := List.find?_some h
    simp [BEq.beq] at this
    exact this

/-- The main mutual induction: if a default read of `(o, p)` appears in a trace
    produced by `triggerInitT` / `evalInitT` / `initPropsT`, then there exists
    a property `ok.qk` that accesses `(o, p)`, and the trigger chain from the
    enclosing object to `ok` gives `transitivelyTriggers` (or `ok` is the
    enclosing object itself). -/
private theorem defaultRead_source_ind (P : Program) (fuel : Nat) :
    -- Part 1: triggerInitT
    (∀ s o' o p, (o, p) ∈ (triggerInitT P fuel s o').2.defaultReads →
      ∃ ok qk, (∃ obj ∈ P, obj.name = ok ∧ ∃ prop ∈ obj.props, prop.name = qk ∧
        (o, p) ∈ prop.init) ∧
      (ok = o' ∨ transitivelyTriggers P o' ok)) ∧
    -- Part 2: evalInitT (called during init of oCtx.propCtx)
    (∀ s accs o p oCtx (objCtx : ObjDecl) (propCtx : PropDecl),
      objCtx ∈ P → objCtx.name = oCtx → propCtx ∈ objCtx.props →
      accs = propCtx.init →
      (o, p) ∈ (evalInitT P fuel s accs).2.2.defaultReads →
      ∃ ok qk, (∃ obj ∈ P, obj.name = ok ∧ ∃ prop ∈ obj.props, prop.name = qk ∧
        (o, p) ∈ prop.init) ∧
      (ok = oCtx ∨ transitivelyTriggers P oCtx ok)) ∧
    -- Part 3: initPropsT (called during init of oCtx with remaining props)
    (∀ s oCtx props o p (objCtx : ObjDecl),
      objCtx ∈ P → objCtx.name = oCtx →
      (∀ prop, prop ∈ props → prop ∈ objCtx.props) →
      (o, p) ∈ (initPropsT P fuel s oCtx props).2.defaultReads →
      ∃ ok qk, (∃ obj ∈ P, obj.name = ok ∧ ∃ prop ∈ obj.props, prop.name = qk ∧
        (o, p) ∈ prop.init) ∧
      (ok = oCtx ∨ transitivelyTriggers P oCtx ok)) := by
  -- Factor out the evalInitT part as a helper that takes `htrig` and works for any fuel
  suffices key : ∀ fuel,
      (∀ s o' o p, (o, p) ∈ (triggerInitT P fuel s o').2.defaultReads →
        ∃ ok qk, (∃ obj ∈ P, obj.name = ok ∧ ∃ prop ∈ obj.props, prop.name = qk ∧
          (o, p) ∈ prop.init) ∧
        (ok = o' ∨ transitivelyTriggers P o' ok)) →
      (∀ s accs o p oCtx (objCtx : ObjDecl) (propCtx : PropDecl),
        objCtx ∈ P → objCtx.name = oCtx → propCtx ∈ objCtx.props →
        (∀ x, x ∈ accs → x ∈ propCtx.init) →
        (o, p) ∈ (evalInitT P fuel s accs).2.2.defaultReads →
        ∃ ok qk, (∃ obj ∈ P, obj.name = ok ∧ ∃ prop ∈ obj.props, prop.name = qk ∧
          (o, p) ∈ prop.init) ∧
        (ok = oCtx ∨ transitivelyTriggers P oCtx ok)) by
    induction fuel with
    | zero =>
      have htrig0 : ∀ s o' o p, (o, p) ∉ (triggerInitT P 0 s o').2.defaultReads := by
        intro s o' o p h
        simp only [triggerInitT, Trace.defaultReads] at h
        cases s.objState o' <;> simp_all
      refine ⟨fun s o' o p h => absurd h (htrig0 s o' o p),
        fun s accs o p oCtx objCtx propCtx hObj hName hProp hInit h =>
          key 0 (fun s o' o p h => absurd h (htrig0 s o' o p))
            s accs o p oCtx objCtx propCtx hObj hName hProp (fun x hx => hInit ▸ hx) h,
        fun s oCtx props o p objCtx hObj hName hSub h => ?_⟩
      induction props generalizing s with
      | nil => simp [initPropsT, Trace.defaultReads] at h
      | cons prop rest ih =>
        simp only [initPropsT] at h
        rw [defaultReads_append] at h
        simp only [List.mem_append] at h
        rcases h with hEval | hRest
        · exact key 0 (fun s o' o p h => absurd h (htrig0 s o' o p))
            s prop.init o p oCtx objCtx prop hObj hName
            (hSub _ (.head _)) (fun x hx => hx) hEval
        · exact ih _ (fun pr hpr => hSub pr (List.mem_cons_of_mem _ hpr)) hRest
    | succ n ih_fuel =>
      obtain ⟨ih_trig, _, ih_init⟩ := ih_fuel
      have htrig : ∀ s o' o p, (o, p) ∈ (triggerInitT P (n+1) s o').2.defaultReads →
          ∃ ok qk, (∃ obj ∈ P, obj.name = ok ∧ ∃ prop ∈ obj.props, prop.name = qk ∧
            (o, p) ∈ prop.init) ∧
          (ok = o' ∨ transitivelyTriggers P o' ok) := by
        intro s o' o p h
        simp only [triggerInitT] at h
        split at h
        · next hUninit =>
          have hBeg : Trace.defaultReads [.beginInit o'] = [] := by
            simp [Trace.defaultReads]
          have hEnd : Trace.defaultReads [.endInit o'] = [] := by
            simp [Trace.defaultReads]
          rw [defaultReads_append, defaultReads_append, hBeg, hEnd,
            List.nil_append, List.append_nil] at h
          split at h
          · simp [Trace.defaultReads] at h
          · next obj hFind =>
            obtain ⟨hMem, hObjName⟩ := findObj_spec hFind
            exact ih_init _ _ _ o p obj hMem hObjName (fun pr hpr => hpr) h
        · simp [Trace.defaultReads] at h
      refine ⟨htrig,
        fun s accs o p oCtx objCtx propCtx hObj hName hProp hInit h =>
          key (n+1) htrig s accs o p oCtx objCtx propCtx hObj hName hProp
            (fun x hx => hInit ▸ hx) h,
        fun s oCtx props o p objCtx hObj hName hSub h => ?_⟩
      induction props generalizing s with
      | nil => simp [initPropsT, Trace.defaultReads] at h
      | cons prop rest ih_props =>
        simp only [initPropsT] at h
        rw [defaultReads_append] at h
        simp only [List.mem_append] at h
        rcases h with hEval | hRest
        · exact key (n+1) htrig s prop.init o p oCtx objCtx prop hObj hName
            (hSub _ (.head _)) (fun x hx => hx) hEval
        · exact ih_props _ (fun pr hpr => hSub pr (List.mem_cons_of_mem _ hpr)) hRest
  -- Now prove the `key` helper: evalInitT default reads come from propCtx.init
  intro fuel htrig s accs o p oCtx objCtx propCtx hObj hName hProp hSub
  induction accs generalizing s with
  | nil => simp [evalInitT, Trace.defaultReads]
  | cons acc rest ih =>
    obtain ⟨oa, pa⟩ := acc
    intro h
    simp only [evalInitT] at h
    rw [defaultReads_append, defaultReads_append] at h
    simp only [List.mem_append] at h
    rcases h with (hTrig | hEvt) | hRest
    · -- Default read in triggerInitT trace
      obtain ⟨ok, qk, hAccess, hChain⟩ := htrig s oa o p hTrig
      refine ⟨ok, qk, hAccess, ?_⟩
      by_cases hEq : oCtx = oa
      · subst hEq; exact hChain
      · have hDT : directlyTriggers P oCtx oa := by
          refine ⟨hEq, objCtx, hObj, hName, propCtx, hProp, (oa, pa), ?_, rfl⟩
          exact hSub _ List.mem_cons_self
        rcases hChain with rfl | hTrans
        · exact Or.inr (.single hDT)
        · exact Or.inr (.trans hDT hTrans)
    · -- The read event itself
      cases hst : (triggerInitT P fuel s oa).1.store oa pa with
      | none =>
        simp [Trace.defaultReads, hst] at hEvt
        obtain ⟨rfl, rfl⟩ := hEvt
        exact ⟨oCtx, propCtx.name, ⟨objCtx, hObj, hName, propCtx, hProp, rfl,
          hSub _ List.mem_cons_self⟩, Or.inl rfl⟩
      | some _ => simp [Trace.defaultReads, hst] at hEvt
    · -- In the rest trace
      exact ih _ (fun x hx => hSub x (List.mem_cons_of_mem _ hx)) hRest

/-! ## beginInit Source Tracking

If `beginInit o` appears in a `triggerInitT` trace, then `o` was triggered
by the root — i.e. `o = o_root ∨ transitivelyTriggers P o_root o`. -/

private theorem beginInit_source_ind (P : Program) (fuel : Nat) :
    -- Part 1: triggerInitT
    (∀ s o_root o, .beginInit o ∈ (triggerInitT P fuel s o_root).2 →
      o = o_root ∨ transitivelyTriggers P o_root o) ∧
    -- Part 2: evalInitT (during init of oCtx.propCtx)
    (∀ s accs o oCtx (objCtx : ObjDecl) (propCtx : PropDecl),
      objCtx ∈ P → objCtx.name = oCtx → propCtx ∈ objCtx.props →
      accs = propCtx.init →
      .beginInit o ∈ (evalInitT P fuel s accs).2.2 →
      o = oCtx ∨ transitivelyTriggers P oCtx o) ∧
    -- Part 3: initPropsT
    (∀ s oCtx props o (objCtx : ObjDecl),
      objCtx ∈ P → objCtx.name = oCtx →
      (∀ prop, prop ∈ props → prop ∈ objCtx.props) →
      .beginInit o ∈ (initPropsT P fuel s oCtx props).2 →
      o = oCtx ∨ transitivelyTriggers P oCtx o) := by
  suffices key : ∀ fuel,
      (∀ s o_root o, .beginInit o ∈ (triggerInitT P fuel s o_root).2 →
        o = o_root ∨ transitivelyTriggers P o_root o) →
      (∀ s accs o oCtx (objCtx : ObjDecl) (propCtx : PropDecl),
        objCtx ∈ P → objCtx.name = oCtx → propCtx ∈ objCtx.props →
        (∀ x, x ∈ accs → x ∈ propCtx.init) →
        .beginInit o ∈ (evalInitT P fuel s accs).2.2 →
        o = oCtx ∨ transitivelyTriggers P oCtx o) by
    induction fuel with
    | zero =>
      have htrig0 : ∀ s o_root o, .beginInit o ∉ (triggerInitT P 0 s o_root).2 := by
        intro s o_root o h
        simp only [triggerInitT] at h; cases s.objState o_root <;> simp_all
      refine ⟨fun s o_root o h => absurd h (htrig0 s o_root o),
        fun s accs o oCtx objCtx propCtx hObj hName hProp hInit h =>
          key 0 (fun s o_root o h => absurd h (htrig0 s o_root o))
            s accs o oCtx objCtx propCtx hObj hName hProp (fun x hx => hInit ▸ hx) h,
        fun s oCtx props o objCtx hObj hName hSub h => ?_⟩
      induction props generalizing s with
      | nil => simp [initPropsT] at h
      | cons prop rest ih =>
        simp only [initPropsT] at h
        rcases List.mem_append.mp h with hEval | hRest
        · exact key 0 (fun s o_root o h => absurd h (htrig0 s o_root o))
            s prop.init o oCtx objCtx prop hObj hName
            (hSub _ (.head _)) (fun x hx => hx) hEval
        · exact ih _ (fun pr hpr => hSub pr (List.mem_cons_of_mem _ hpr)) hRest
    | succ n ih_fuel =>
      obtain ⟨ih_trig, _, ih_init⟩ := ih_fuel
      have htrig : ∀ s o_root o, .beginInit o ∈ (triggerInitT P (n+1) s o_root).2 →
          o = o_root ∨ transitivelyTriggers P o_root o := by
        intro s o_root o h
        simp only [triggerInitT] at h
        split at h
        · next hUninit =>
          rw [List.mem_append, List.mem_append] at h
          rcases h with (hBI | hInit') | hEI
          · simp only [List.mem_singleton] at hBI
            exact Or.inl (StepEvent.beginInit.inj hBI)
          · split at hInit'
            · simp at hInit'
            · next obj hFind =>
              obtain ⟨hMem, hObjName⟩ := findObj_spec hFind
              have := ih_init _ _ _ o obj hMem hObjName (fun pr hpr => hpr) hInit'
              rcases this with rfl | hTT
              · exact Or.inl rfl
              · exact Or.inr hTT
          · simp at hEI
        · simp at h
      refine ⟨htrig,
        fun s accs o oCtx objCtx propCtx hObj hName hProp hInit h =>
          key (n+1) htrig s accs o oCtx objCtx propCtx hObj hName hProp
            (fun x hx => hInit ▸ hx) h,
        fun s oCtx props o objCtx hObj hName hSub h => ?_⟩
      induction props generalizing s with
      | nil => simp [initPropsT] at h
      | cons prop rest ih_props =>
        simp only [initPropsT] at h
        rcases List.mem_append.mp h with hEval | hRest
        · exact key (n+1) htrig s prop.init o oCtx objCtx prop hObj hName
            (hSub _ (.head _)) (fun x hx => hx) hEval
        · exact ih_props _ (fun pr hpr => hSub pr (List.mem_cons_of_mem _ hpr)) hRest
  -- Now prove the `key` helper: evalInitT beginInit events come from triggers
  intro fuel htrig s accs o oCtx objCtx propCtx hObj hName hProp hSub
  induction accs generalizing s with
  | nil => simp [evalInitT]
  | cons acc rest ih =>
    obtain ⟨oa, pa⟩ := acc
    intro h
    simp only [evalInitT] at h
    rw [List.mem_append, List.mem_append] at h
    rcases h with (hTrig | hEvt) | hRest
    · -- beginInit in triggerInitT trace
      rcases htrig s oa o hTrig with rfl | hTT
      · -- o = oa, so oCtx directly triggers o
        by_cases hEq : oCtx = o
        · exact Or.inl hEq.symm
        · have hDT : directlyTriggers P oCtx o := by
            refine ⟨hEq, objCtx, hObj, hName, propCtx, hProp, (o, pa), ?_, rfl⟩
            exact hSub _ List.mem_cons_self
          exact Or.inr (.single hDT)
      · by_cases hEq : oCtx = oa
        · subst hEq; exact Or.inr hTT
        · have hDT : directlyTriggers P oCtx oa := by
            refine ⟨hEq, objCtx, hObj, hName, propCtx, hProp, (oa, pa), ?_, rfl⟩
            exact hSub _ List.mem_cons_self
          exact Or.inr (.trans hDT hTT)
    · -- The read event itself — not a beginInit
      cases hst : (triggerInitT P fuel s oa).1.store oa pa <;> simp_all
    · -- In the rest trace
      exact ih _ (fun x hx => hSub x (List.mem_cons_of_mem _ hx)) hRest

/-- If `beginInit o` appears in a `triggerInitT` trace starting from `o_root`,
    then `o_root` (transitively) triggers `o`. -/
theorem beginInit_triggered_by (P : Program) (fuel : Nat) (s : State)
    (o_root o : ObjName)
    (h : .beginInit o ∈ (triggerInitT P fuel s o_root).2) :
    o = o_root ∨ transitivelyTriggers P o_root o :=
  (beginInit_source_ind P fuel).1 s o_root o h

/-! ## Default Read Implies Object Was Triggered

The key lemma for soundness: if a default read of `(o, p)` occurs during
`triggerInitT P fuel s o_root`, and `o` was not initializing at the start,
then `o` was triggered by `o_root`.

The proof combines two facts:
1. A defaultRead of `(o, p)` requires `o` to be `.initializing` at read time
2. Since `o` starts not-initializing, `beginInit o` must appear in the trace
3. By `beginInit_triggered_by`, we get the trigger chain

We prove (2) directly: if a defaultRead of `(o, p)` occurs and `o` starts
not-initializing, then `o = o_root ∨ transitivelyTriggers P o_root o`. -/

/-- **Combined cycle witness**: if a default read of `(o, p)` occurs during
    `triggerInitT P fuel s o_root`, then there exists a property `ok.qk` that
    accesses `(o, p)`, AND:
    - `ok = o_root ∨ transitivelyTriggers P o_root ok` (from `defaultRead_source_ind`)
    - `ok = o ∨ transitivelyTriggers P o ok` (ok was triggered during o's init)

    The second conclusion is the key new piece: it says `o` triggers `ok`,
    which is needed to close the cycle.

    **Proof strategy**: When a defaultRead of `(o, p)` occurs in `evalInitT`
    processing access `(o, p)`, we have `store o p = none` after triggering `o`.
    For this to happen, `o` must be `.initializing` (otherwise triggerInit
    fully initializes it and writes all props). Since `o` is `.initializing`,
    the triggering of `o` happened earlier, and the current evaluation is
    happening within the scope of `o`'s initialization. Thus everything
    triggered between `beginInit o` and the read is triggered from `o`'s context.

    We prove this by mutual induction on fuel, tracking the "active initializer"
    context through the recursion. -/
private theorem defaultRead_cycle_witness_ind (P : Program) (hWF : P.WellFormed)
    (fuel : Nat) :
    -- Part 1: triggerInitT — when o starts uninitialized, any defaultRead of (o, p)
    -- means ok was triggered during o's init
    (∀ s o_root o p,
      s.objState o = .uninitialized →
      (o, p) ∈ (triggerInitT P fuel s o_root).2.defaultReads →
      ∃ ok qk, (∃ obj ∈ P, obj.name = ok ∧ ∃ prop ∈ obj.props, prop.name = qk ∧
        (o, p) ∈ prop.init) ∧
      (ok = o ∨ transitivelyTriggers P o ok)) ∧
    -- Part 2: evalInitT — when o is initializing and we're evaluating within
    -- an object oCtx where oCtx = o ∨ transitivelyTriggers P o oCtx
    (∀ s accs o p oCtx (objCtx : ObjDecl) (propCtx : PropDecl),
      objCtx ∈ P → objCtx.name = oCtx → propCtx ∈ objCtx.props →
      accs = propCtx.init →
      s.objState o = .initializing →
      (oCtx = o ∨ transitivelyTriggers P o oCtx) →
      (o, p) ∈ (evalInitT P fuel s accs).2.2.defaultReads →
      ∃ ok qk, (∃ obj ∈ P, obj.name = ok ∧ ∃ prop ∈ obj.props, prop.name = qk ∧
        (o, p) ∈ prop.init) ∧
      (ok = o ∨ transitivelyTriggers P o ok)) ∧
    -- Part 3: initPropsT — when o is initializing and we're initializing oCtx
    -- where oCtx = o ∨ transitivelyTriggers P o oCtx
    (∀ s oCtx props o p (objCtx : ObjDecl),
      objCtx ∈ P → objCtx.name = oCtx →
      (∀ prop, prop ∈ props → prop ∈ objCtx.props) →
      s.objState o = .initializing →
      (oCtx = o ∨ transitivelyTriggers P o oCtx) →
      (o, p) ∈ (initPropsT P fuel s oCtx props).2.defaultReads →
      ∃ ok qk, (∃ obj ∈ P, obj.name = ok ∧ ∃ prop ∈ obj.props, prop.name = qk ∧
        (o, p) ∈ prop.init) ∧
      (ok = o ∨ transitivelyTriggers P o ok)) := by
  -- Factor out the evalInitT part as `key`: when o is initializing, evalInitT
  -- default reads come from a property in o's trigger chain.
  suffices key : ∀ fuel,
      -- Assuming Part 1 at this fuel level:
      (∀ s o_root o p,
        s.objState o = .uninitialized →
        (o, p) ∈ (triggerInitT P fuel s o_root).2.defaultReads →
        ∃ ok qk, (∃ obj ∈ P, obj.name = ok ∧ ∃ prop ∈ obj.props, prop.name = qk ∧
          (o, p) ∈ prop.init) ∧
        (ok = o ∨ transitivelyTriggers P o ok)) →
      -- Then Part 2 holds:
      (∀ s accs o p oCtx (objCtx : ObjDecl) (propCtx : PropDecl),
        objCtx ∈ P → objCtx.name = oCtx → propCtx ∈ objCtx.props →
        (∀ x, x ∈ accs → x ∈ propCtx.init) →
        s.objState o = .initializing →
        (oCtx = o ∨ transitivelyTriggers P o oCtx) →
        (o, p) ∈ (evalInitT P fuel s accs).2.2.defaultReads →
        ∃ ok qk, (∃ obj ∈ P, obj.name = ok ∧ ∃ prop ∈ obj.props, prop.name = qk ∧
          (o, p) ∈ prop.init) ∧
        (ok = o ∨ transitivelyTriggers P o ok)) by
    -- Main fuel induction
    induction fuel with
    | zero =>
      -- At fuel 0, triggerInitT produces empty trace, so no defaultReads
      have htrig0 : ∀ s o_root o p, (o, p) ∉ (triggerInitT P 0 s o_root).2.defaultReads := by
        intro s o_root o p h
        simp only [triggerInitT, Trace.defaultReads] at h
        cases s.objState o_root <;> simp_all
      refine ⟨fun s o_root o p _ h => absurd h (htrig0 s o_root o p),
        fun s accs o p oCtx objCtx propCtx hObj hName hProp hInit hI hChain h =>
          key 0 (fun s o_root o p _ h => absurd h (htrig0 s o_root o p))
            s accs o p oCtx objCtx propCtx hObj hName hProp (fun x hx => hInit ▸ hx)
            hI hChain h,
        fun s oCtx props o p objCtx hObj hName hSub hI hChain h => ?_⟩
      -- initPropsT at fuel 0
      induction props generalizing s with
      | nil => simp [initPropsT, Trace.defaultReads] at h
      | cons prop rest ih =>
        simp only [initPropsT] at h
        rw [defaultReads_append] at h
        simp only [List.mem_append] at h
        rcases h with hEval | hRest
        · exact key 0 (fun s o_root o p _ h => absurd h (htrig0 s o_root o p))
            s prop.init o p oCtx objCtx prop hObj hName
            (hSub _ (.head _)) (fun x hx => hx) hI hChain hEval
        · have hI' : ((evalInitT P 0 s prop.init).1.writeProperty oCtx prop.name
              (evalInitT P 0 s prop.init).2.1).objState o = .initializing := by
            rw [State.writeProperty_objState, evalInitT_state]
            rw [evalInit_preserves_objState P 0 s o prop.init (by rw [hI]; decide)]
            exact hI
          exact ih _ (fun pr hpr => hSub pr (List.mem_cons_of_mem _ hpr)) hI' hRest
    | succ n ih_fuel =>
      obtain ⟨ih_trig, _, ih_init⟩ := ih_fuel
      -- Part 1 at fuel n+1
      have htrig : ∀ s o_root o p,
          s.objState o = .uninitialized →
          (o, p) ∈ (triggerInitT P (n+1) s o_root).2.defaultReads →
          ∃ ok qk, (∃ obj ∈ P, obj.name = ok ∧ ∃ prop ∈ obj.props, prop.name = qk ∧
            (o, p) ∈ prop.init) ∧
          (ok = o ∨ transitivelyTriggers P o ok) := by
        intro s o_root o p hU h
        simp only [triggerInitT] at h
        split at h
        · next hUninit =>
          -- o_root is uninitialized; strip beginInit/endInit from trace
          have hBeg : Trace.defaultReads [.beginInit o_root] = [] := by
            simp [Trace.defaultReads]
          have hEnd : Trace.defaultReads [.endInit o_root] = [] := by
            simp [Trace.defaultReads]
          rw [defaultReads_append, defaultReads_append, hBeg, hEnd,
            List.nil_append, List.append_nil] at h
          split at h
          · simp [Trace.defaultReads] at h
          · next obj hFind =>
            obtain ⟨hMem, hObjName⟩ := findObj_spec hFind
            -- DefaultRead is in initPropsT P n s' o_root obj.props
            -- where s' = s.setObjState o_root .initializing
            by_cases hEq : o_root = o
            · -- o_root = o: o is now initializing, apply Part 3 at fuel n
              subst hEq
              exact ih_init (s.setObjState o_root .initializing) o_root obj.props o_root p
                obj hMem hObjName (fun pr hpr => hpr)
                (by simp) (Or.inl rfl) h
            · -- o_root ≠ o: o is still uninitialized in s.setObjState o_root .initializing
              -- The defaultRead of (o, p) is in initPropsT P n s' o_root.
              -- Key argument: o never becomes .initializing (exec_preserves_not_initializing),
              -- so it's either .uninitialized or .initialized at each step.
              -- Once .initialized (after some triggerInit at fuel n ≥ 1), store o p ≠ none
              -- and stays non-none (exec_preserves for store), so no further defaultReads.
              -- Therefore the defaultRead is in a triggerInitT P n s_cur oa subcall
              -- where o is still .uninitialized. Apply ih_trig at fuel n.
              -- (For fuel n = 0, this case is unreachable in practice since P.length ≥ 2
              -- when o ≠ o_root and both objects are in P.)
              sorry -- propagation through initPropsT/evalInitT with o uninitialized
        · simp [Trace.defaultReads] at h
      refine ⟨htrig,
        fun s accs o p oCtx objCtx propCtx hObj hName hProp hInit hI hChain h =>
          key (n+1) htrig s accs o p oCtx objCtx propCtx hObj hName hProp
            (fun x hx => hInit ▸ hx) hI hChain h,
        fun s oCtx props o p objCtx hObj hName hSub hI hChain h => ?_⟩
      -- Part 3 at fuel n+1: initPropsT
      induction props generalizing s with
      | nil => simp [initPropsT, Trace.defaultReads] at h
      | cons prop rest ih_props =>
        simp only [initPropsT] at h
        rw [defaultReads_append] at h
        simp only [List.mem_append] at h
        rcases h with hEval | hRest
        · exact key (n+1) htrig s prop.init o p oCtx objCtx prop hObj hName
            (hSub _ (.head _)) (fun x hx => hx) hI hChain hEval
        · have hI' : ((evalInitT P (n+1) s prop.init).1.writeProperty oCtx prop.name
              (evalInitT P (n+1) s prop.init).2.1).objState o = .initializing := by
            rw [State.writeProperty_objState, evalInitT_state]
            rw [evalInit_preserves_objState P (n+1) s o prop.init (by rw [hI]; decide)]
            exact hI
          exact ih_props _ (fun pr hpr => hSub pr (List.mem_cons_of_mem _ hpr)) hI' hRest
  -- Now prove the `key` helper: evalInitT with o initializing
  intro fuel htrig s accs o p oCtx objCtx propCtx hObj hName hProp hSub hI hChain
  induction accs generalizing s with
  | nil => simp [evalInitT, Trace.defaultReads]
  | cons acc rest ih =>
    obtain ⟨oa, pa⟩ := acc
    intro h
    simp only [evalInitT] at h
    rw [defaultReads_append, defaultReads_append] at h
    simp only [List.mem_append] at h
    rcases h with (hTrig | hEvt) | hRest
    · -- Default read in triggerInitT trace
      -- o is initializing → not uninitialized → triggerInit preserves o's state
      -- So o is still initializing in the state after triggerInit
      -- The defaultRead is from a sub-call; o might be uninitialized there
      -- if the triggerInitT drills into another object that then drills into o...
      -- no: o is initializing in s, so in triggerInitT P fuel s oa, o stays initializing
      -- (exec_preserves: s.objState o ≠ .uninitialized → preserved)
      -- But the defaultRead of (o,p) is in triggerInitT trace. Since o is initializing
      -- at the start, we can apply htrig (Part 1)... but Part 1 requires o uninitialized!
      -- Actually: o is initializing, not uninitialized. So Part 1 doesn't apply.
      -- We need the result from defaultRead_source_ind Part 1 instead:
      -- defaultRead_source_ind gives: ∃ ok qk, ... ∧ (ok = oa ∨ transitivelyTriggers P oa ok)
      -- We also know: oCtx triggers oa (since (oa,pa) ∈ propCtx.init)
      -- And: oCtx = o ∨ transitivelyTriggers P o oCtx (given)
      -- So: o triggers oCtx triggers oa triggers ok → transitivelyTriggers P o ok
      obtain ⟨ok, qk, hAccess, hChainOa⟩ :=
        (defaultRead_source_ind P fuel).1 s oa o p hTrig
      refine ⟨ok, qk, hAccess, ?_⟩
      -- Build trigger chain: o →* oCtx → oa →* ok
      rcases hChainOa with rfl | hTT_oa_ok
      · -- ok = oa: after rfl, oa is gone, ok remains
        -- Need: ok = o ∨ transitivelyTriggers P o ok
        -- hSub : (ok, pa) :: rest ⊆ propCtx.init
        by_cases hEqCtx : oCtx = ok
        · -- oCtx = ok; chain from o to ok = oCtx
          subst hEqCtx; exact hChain
        · -- oCtx ≠ ok
          have hDT : directlyTriggers P oCtx ok := by
            refine ⟨hEqCtx, objCtx, hObj, hName, propCtx, hProp, (ok, pa), ?_, rfl⟩
            exact hSub _ List.mem_cons_self
          rcases hChain with rfl | hTT_o_ctx
          · exact Or.inr (.single hDT)
          · exact Or.inr (transitivelyTriggers_append hTT_o_ctx (.single hDT))
      · -- transitivelyTriggers P oa ok
        by_cases hEqCtx : oCtx = oa
        · -- oCtx = oa
          subst hEqCtx
          rcases hChain with rfl | hTT_o_ctx
          · exact Or.inr hTT_oa_ok
          · exact Or.inr (transitivelyTriggers_append hTT_o_ctx hTT_oa_ok)
        · have hDT : directlyTriggers P oCtx oa := by
            refine ⟨hEqCtx, objCtx, hObj, hName, propCtx, hProp, (oa, pa), ?_, rfl⟩
            exact hSub _ List.mem_cons_self
          rcases hChain with rfl | hTT_o_ctx
          · exact Or.inr (transitivelyTriggers_append (.single hDT) hTT_oa_ok)
          · exact Or.inr (transitivelyTriggers_append
              (transitivelyTriggers_append hTT_o_ctx (.single hDT)) hTT_oa_ok)
    · -- The read event itself: defaultRead (oa, pa) where (o, p) ∈ defaultReads [evt]
      cases hst : (triggerInitT P fuel s oa).1.store oa pa with
      | none =>
        -- evt = .defaultRead oa pa, so (o,p) = (oa,pa)
        simp [Trace.defaultReads, hst] at hEvt
        obtain ⟨rfl, rfl⟩ := hEvt
        -- The accessing property is propCtx itself (access (o,p) ∈ propCtx.init)
        exact ⟨oCtx, propCtx.name, ⟨objCtx, hObj, hName, propCtx, hProp, rfl,
          hSub _ List.mem_cons_self⟩, hChain⟩
      | some _ => simp [Trace.defaultReads, hst] at hEvt
    · -- In the rest trace
      have hI' : (triggerInitT P fuel s oa).1.objState o = .initializing := by
        rw [triggerInitT_state]
        rw [triggerInit_preserves_objState P fuel s o oa (by rw [hI]; decide)]
        exact hI
      exact ih _ (fun x hx => hSub x (List.mem_cons_of_mem _ hx)) hI' hRest

/-- User-facing version: if `(o, p)` has a default read in the trace of
    `triggerInitT P fuel s o_root` and `o` was uninitialized at the start,
    then there is a property `ok.qk` that accesses `(o, p)` and is triggered
    from `o`: `ok = o ∨ transitivelyTriggers P o ok`. -/
theorem defaultRead_cycle_witness (P : Program) (hWF : P.WellFormed)
    (fuel : Nat) (s : State) (o_root o : ObjName) (p : PropName)
    (hUninit : s.objState o = .uninitialized)
    (hDR : (o, p) ∈ (triggerInitT P fuel s o_root).2.defaultReads) :
    ∃ ok qk, (∃ obj ∈ P, obj.name = ok ∧ ∃ prop ∈ obj.props, prop.name = qk ∧
      (o, p) ∈ prop.init) ∧
    (ok = o ∨ transitivelyTriggers P o ok) :=
  (defaultRead_cycle_witness_ind P hWF fuel).1 s o_root o p hUninit hDR

end TAPL.StaticInit
