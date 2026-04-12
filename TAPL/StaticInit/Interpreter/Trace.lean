/-
# Static Initialization Analysis — Trace Agreement

Proves that the traced fuel-based interpreter (`evalInitT`, `triggerInitT`,
`initPropsT`) computes the same states and values as the untraced version.

The trace types and interpreter are in `Interpreter/Interpreter.lean`.
-/
import TAPL.StaticInit.Interpreter.ExecInvariants
import TAPL.StaticInit.Graph.TriggerCycleBridge

namespace TAPL.StaticInit

instance : Inhabited PropDecl := ⟨{ init := [] }⟩

/-! ## Agreement with Untraced Evaluation

The traced functions compute the same states and values as the originals. -/

theorem triggerInitT_state (P : Program) (fuel : Nat) (s : State) (o : Nat) :
    (triggerInitT P fuel s o).1 = triggerInit P fuel s o := by
  sorry

theorem evalInitT_state (P : Program) (fuel : Nat) (s : State)
    (accs : List PropAccess) :
    (evalInitT P fuel s accs).1 = (evalInit P fuel s accs).1 := by
  sorry

theorem evalInitT_value (P : Program) (fuel : Nat) (s : State)
    (accs : List PropAccess) :
    (evalInitT P fuel s accs).2.1 = (evalInit P fuel s accs).2 := by
  sorry

theorem initPropsT_state (P : Program) (fuel : Nat) (s : State) (o : Nat)
    (nextIdx : Nat) (props : List PropDecl) :
    (initPropsT P fuel s o nextIdx props).1 = initProps P fuel s o nextIdx props := by
  sorry

/-! ## Key Trace Lemmas -/

/-- Every `beginInit` in a `triggerInitT` trace corresponds to an object that was
    `uninitialized` at the start. -/
theorem beginInit_was_uninitialized (P : Program) (fuel : Nat) (s : State) (o : Nat)
    (o' : Nat)
    (h_begin : .beginInit o' ∈ (triggerInitT P fuel s o).2) :
    s.objState o' = .uninitialized := by
  sorry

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
