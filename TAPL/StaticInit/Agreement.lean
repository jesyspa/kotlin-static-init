/-
# Static Initialization Analysis — Interpreter / Small-Step Agreement

Proves that the fuel-based interpreter (`triggerInit`, `evalInit`, `initProps`)
and the small-step operational semantics (`step`, `steps`) compute the same
final states, given sufficient fuel.

## Full Proof Chain

The overall equivalence between the three representations is:

1. **Fuel-based interpreter ↔ small-step** (this file):
   `triggerInit_reaches_steps` (forward) and `steps_reaches_triggerInit`
   (backward) establish that the fuel-based interpreter and the small-step
   semantics compute the same final states.

2. **Traced interpreter ≡ untraced interpreter** (`Trace.lean`):
   `triggerInitT_state`, `evalInitT_state`, `initPropsT_state` show that
   the traced variants compute identical states to their untraced
   counterparts — the trace is purely observational.

The `step` function (and its iterated form `steps`) is needed for
computability: `steps`/`run` are used in executable examples and in the
definition of `hasDefaultRead` / `mayBeUninitialized`.

## Proof Architecture

The agreement proof ties fuel to `uninitCount s P` — the number of
program-declared objects still uninitialized in state `s`. The theorem
is proved by induction on `n` where `uninitCount s P ≤ n` and
`fuel = n + 1`:

- **Base case** (n = 0, fuel = 1): All program objects are already
  initialized or initializing. Under `WellFormed`, property accesses
  only refer to program objects, so no nested triggers are needed.
- **Inductive step** (n → n+1): Triggering an uninitialized program
  object decreases `uninitCount` by 1, so the IH applies to nested calls.
-/
import TAPL.StaticInit.ExecInvariants

namespace TAPL.StaticInit

/-! ## uninitCount — Fuel Sufficiency Measure -/

/-- The number of program-declared objects that are uninitialized in state `s`. -/
private def uninitCount (s : State) (P : Program) : Nat :=
  (P.objNames.filter (fun o => s.objState o == .uninitialized)).length

private lemma filter_uninit_sublist_of_setObjState (s : State) (P : Program)
    (o : ObjName) (st : ObjState) (hst : st ≠ .uninitialized) :
    (P.objNames.filter (fun x => (s.setObjState o st).objState x == .uninitialized)).Sublist
    (P.objNames.filter (fun x => s.objState x == .uninitialized)) := by
  apply List.monotone_filter_right
  intro a ha
  simp only [beq_iff_eq] at ha ⊢
  by_cases heq : a = o
  · simp [State.setObjState, Function.update, heq] at ha; exact absurd ha hst
  · simp [State.setObjState, Function.update, heq] at ha; exact ha

/-- Setting an object to initializing cannot increase uninitCount. -/
private lemma uninitCount_setObjState_initializing_le (s : State) (P : Program)
    (o : ObjName) :
    uninitCount (s.setObjState o .initializing) P ≤ uninitCount s P := by
  exact (filter_uninit_sublist_of_setObjState s P o .initializing (by decide)).length_le

/-- Writing a property doesn't change uninitCount. -/
private lemma uninitCount_writeProperty (s : State) (P : Program)
    (o : ObjName) (p : PropName) (v : Value) :
    uninitCount (s.writeProperty o p v) P = uninitCount s P := by
  simp [uninitCount, State.writeProperty]

/-- Setting an object to initialized doesn't increase uninitCount. -/
private lemma uninitCount_setObjState_initialized_le (s : State) (P : Program)
    (o : ObjName) :
    uninitCount (s.setObjState o .initialized) P ≤ uninitCount s P := by
  exact (filter_uninit_sublist_of_setObjState s P o .initialized (by decide)).length_le

/-- uninitCount is 0 implies no program object is uninitialized. -/
private lemma uninitCount_zero_not_uninit (s : State) (P : Program)
    (h : uninitCount s P = 0) (o : ObjName) (ho : o ∈ P.objNames) :
    s.objState o ≠ .uninitialized := by
  unfold uninitCount at h
  rw [List.length_eq_zero_iff] at h
  rw [List.filter_eq_nil_iff] at h
  intro habs
  exact h o ho (by simp [habs])

/-- Setting an uninit program object to initializing strictly decreases uninitCount. -/
private lemma uninitCount_setObjState_initializing_lt (s : State) (P : Program)
    (o : ObjName) (ho : o ∈ P.objNames) (hUninit : s.objState o = .uninitialized) :
    uninitCount (s.setObjState o .initializing) P < uninitCount s P := by
  unfold uninitCount
  have h_old : o ∈ P.objNames.filter (fun x => s.objState x == .uninitialized) :=
    List.mem_filter.mpr ⟨ho, by simp [hUninit]⟩
  have h_new : o ∉ P.objNames.filter (fun x =>
      (s.setObjState o .initializing).objState x == .uninitialized) := by
    intro hmem
    have := (List.mem_filter.mp hmem).2
    simp [State.setObjState, Function.update_self] at this
  have hSublist := filter_uninit_sublist_of_setObjState s P o .initializing (by decide)
  have hle := hSublist.length_le
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso; exact h_new (hSublist.eq_of_length heq ▸ h_old)

/-- If P.findObj o = some obj, then o ∈ P.objNames. -/
private lemma findObj_mem_objNames (P : Program) (o : ObjName) (obj : ObjDecl)
    (h : P.findObj o = some obj) : o ∈ P.objNames := by
  simp [Program.findObj] at h
  have hmem := List.mem_of_find?_eq_some h
  have hname := List.find?_some h
  simp [beq_iff_eq] at hname
  simp [Program.objNames]
  exact ⟨obj, hmem, hname⟩

/-- Monotonicity of uninitCount through triggerInit. -/
private lemma uninitCount_triggerInit_le (P : Program) (fuel : Nat)
    (s : State) (o : ObjName) :
    uninitCount (triggerInit P fuel s o) P ≤ uninitCount s P := by
  unfold uninitCount
  apply List.Sublist.length_le
  apply List.monotone_filter_right
  intro a ha
  simp only [beq_iff_eq] at ha ⊢
  by_contra habs
  push_neg at habs
  rw [triggerInit_preserves_objState P fuel s a o habs] at ha
  exact habs ha

/-- Monotonicity of uninitCount through evalInit. -/
private lemma uninitCount_evalInit_le (P : Program) (fuel : Nat)
    (s : State) (accs : List PropAccess) :
    uninitCount (evalInit P fuel s accs).1 P ≤ uninitCount s P := by
  induction accs generalizing s with
  | nil => simp [evalInit]
  | cons acc rest ih =>
    unfold evalInit
    calc uninitCount (evalInit P fuel (triggerInit P fuel s acc.1) rest).1 P
        ≤ uninitCount (triggerInit P fuel s acc.1) P := ih _
      _ ≤ uninitCount s P := uninitCount_triggerInit_le P fuel s acc.1

/-- Monotonicity of uninitCount through initProps. -/
private lemma uninitCount_initProps_le (P : Program) (fuel : Nat)
    (s : State) (o : ObjName) (props : List PropDecl) :
    uninitCount (initProps P fuel s o props) P ≤ uninitCount s P := by
  induction props generalizing s with
  | nil => simp [initProps]
  | cons prop rest ih =>
    simp only [initProps]
    calc uninitCount (initProps P fuel _ o rest) P
        ≤ uninitCount ((evalInit P fuel s prop.init).1.writeProperty
            o prop.name (evalInit P fuel s prop.init).2) P := ih _
      _ = uninitCount (evalInit P fuel s prop.init).1 P := by
            rw [uninitCount_writeProperty]
      _ ≤ uninitCount s P := uninitCount_evalInit_le P fuel s prop.init

/-! ## Value Combining -/

/-- Combine two values: poison if either is poison, proper if both are proper.
    This matches the combining logic used in both the step function and the
    interpreter. -/
private def combineVal (v₁ v₂ : Value) : Value :=
  match v₁, v₂ with
  | .poison, _ => .poison
  | _, .poison => .poison
  | .proper, .proper => .proper

private lemma combineVal_proper_left (v : Value) : combineVal .proper v = v := by
  cases v <;> simp [combineVal]

private lemma combineVal_proper_right (v : Value) : combineVal v .proper = v := by
  cases v <;> simp [combineVal]

private lemma combineVal_assoc (a b c : Value) :
    combineVal (combineVal a b) c = combineVal a (combineVal b c) := by
  cases a <;> cases b <;> cases c <;> simp [combineVal]

/-- The inline match used in evalInit and the step function is definitionally
    equal to `combineVal`. -/
private lemma match_eq_combineVal (a b : Value) :
    (match a, b with
     | .poison, _ => Value.poison
     | _, .poison => Value.poison
     | .proper, .proper => Value.proper) = combineVal a b := by
  cases a <;> cases b <;> rfl

/-- Key lemma for the combining: the nested match from evalInit unfolding equals
    combineVal applied to the readVal and the recursive result.
    We state this for abstract values to avoid matching issues. -/
private lemma combine_match_eq (readVal restVal : Value) :
    (match readVal, restVal with
     | .poison, _ => Value.poison
     | _, .poison => Value.poison
     | .proper, .proper => Value.proper) =
    combineVal readVal restVal := by
  cases readVal <;> cases restVal <;> rfl

/-- Helper to close the value combining goals in forward_mutual.
    The goal is: combineVal val (inline_match) = combineVal (combineVal val readVal) restVal
    where inline_match = match readVal, restVal with ... = combineVal readVal restVal.
    We prove this by just case-splitting everything. -/
private lemma combine_value_goal (val : Value)
    (storeVal : Option Value) (restVal : Value) :
    combineVal val
      (match (match storeVal with | some v => v | none => .poison), restVal with
       | .poison, _ => .poison | _, .poison => .poison | .proper, .proper => .proper) =
    combineVal (combineVal val (match storeVal with | some rv => rv | none => .poison)) restVal := by
  cases val <;> cases storeVal with
  | none => cases restVal <;> simp [combineVal]
  | some v => cases v <;> cases restVal <;> simp [combineVal]

/-! ## Helper: Composing Step Sequences -/

/-- Composing: `(steps (m + n)).fst` = `steps n` from `(steps m).fst`. -/
lemma steps_add_fst (P : Program) (c : Config) (m n : Nat) :
    (steps P c (m + n)).1 = (steps P (steps P c m).1 n).1 := by
  induction m generalizing c with
  | zero => simp [steps]
  | succ m ih =>
    simp only [Nat.succ_add, steps]
    match hstep : step P c with
    | none =>
      symm
      cases n with
      | zero => simp [steps]
      | succ n => simp [steps, hstep]
    | some ⟨c', _evt⟩ =>
      exact ih c'

/-! ## Single-Step Lemmas -/

private lemma step_trigger_uninit_found (P : Program) (s : State) (o : ObjName)
    (obj : ObjDecl) (rest : List Frame)
    (hUninit : s.objState o = .uninitialized)
    (hFind : P.findObj o = some obj) :
    step P ⟨s, .trigger o :: rest⟩ =
      some (⟨s.setObjState o .initializing, .initObj o obj.props :: rest⟩,
            .beginInit o) := by
  simp [step, hUninit, hFind]

private lemma step_trigger_uninit_not_found (P : Program) (s : State)
    (o : ObjName) (rest : List Frame)
    (hUninit : s.objState o = .uninitialized)
    (hFind : P.findObj o = none) :
    step P ⟨s, .trigger o :: rest⟩ =
      some (⟨(s.setObjState o .initializing).setObjState o .initialized, rest⟩,
            .beginInit o) := by
  simp [step, hUninit, hFind]

private lemma step_trigger_not_uninit (P : Program) (s : State) (o : ObjName)
    (st : ObjState) (rest : List Frame)
    (hSt : s.objState o = st) (hNot : st ≠ .uninitialized) :
    step P ⟨s, .trigger o :: rest⟩ =
      some (⟨s, rest⟩, .triggerSkip o st) := by
  cases st with
  | uninitialized => exact absurd rfl hNot
  | initializing => simp [step, hSt]
  | initialized => simp [step, hSt]

private lemma step_initObj_nil (P : Program) (s : State) (o : ObjName)
    (rest : List Frame) :
    step P ⟨s, .initObj o [] :: rest⟩ =
      some (⟨s.setObjState o .initialized, rest⟩, .endInit o) := by
  simp [step]

private lemma step_initObj_cons (P : Program) (s : State) (o : ObjName)
    (prop : PropDecl) (remaining : List PropDecl) (rest : List Frame) :
    step P ⟨s, .initObj o (prop :: remaining) :: rest⟩ =
      some (⟨s, .evalAndWrite o prop.name prop.init .proper remaining :: rest⟩,
            .silent) := by
  simp [step]

private lemma step_evalAndWrite_done (P : Program) (s : State) (o : ObjName)
    (p : PropName) (v : Value) (remaining : List PropDecl) (rest : List Frame) :
    step P ⟨s, .evalAndWrite o p [] v remaining :: rest⟩ =
      some (⟨s.writeProperty o p v, .initObj o remaining :: rest⟩,
            .silent) := by
  simp [step]

private lemma step_evalAndWrite_access_uninit (P : Program) (s : State)
    (o : ObjName) (p : PropName) (o' : ObjName) (p' : PropName)
    (restAccesses : List PropAccess) (v : Value)
    (remaining : List PropDecl) (rest : List Frame)
    (hUninit : s.objState o' = .uninitialized) :
    step P ⟨s, .evalAndWrite o p ((o', p') :: restAccesses) v remaining :: rest⟩ =
      some (⟨s, .trigger o' ::
                .evalAndWrite o p ((o', p') :: restAccesses) v remaining :: rest⟩,
            .silent) := by
  simp [step, hUninit]

private lemma step_evalAndWrite_access_not_uninit (P : Program) (s : State)
    (o : ObjName) (p : PropName) (o' : ObjName) (p' : PropName)
    (restAccesses : List PropAccess) (v : Value)
    (remaining : List PropDecl) (rest : List Frame)
    (hNot : s.objState o' ≠ .uninitialized) :
    step P ⟨s, .evalAndWrite o p ((o', p') :: restAccesses) v remaining :: rest⟩ =
      some (⟨s, .evalAndWrite o p restAccesses
                  (combineVal v (match s.store o' p' with
                    | some rv => rv | none => .poison))
                  remaining :: rest⟩,
            match s.store o' p' with
            | none => .defaultRead o' p'
            | some _ => .properRead o' p') := by
  cases hSt : s.objState o' with
  | uninitialized => exact absurd hSt hNot
  | initializing =>
    cases v <;> (cases hStore : s.store o' p' with
                 | none => simp [step, hSt, hStore, combineVal]
                 | some rv => cases rv <;> simp [step, hSt, hStore, combineVal])
  | initialized =>
    cases v <;> (cases hStore : s.store o' p' with
                 | none => simp [step, hSt, hStore, combineVal]
                 | some rv => cases rv <;> simp [step, hSt, hStore, combineVal])

/-! ## Steps Helper Lemmas -/

/-- One step gives us the next config (fst projection). -/
private lemma steps_one_fst (P : Program) (c c' : Config) (evt : StepEvent)
    (h : step P c = some (c', evt)) :
    (steps P c 1).1 = c' := by
  simp [steps, h, steps]

/-! ## triggerInit Guarantees -/

/-- After `triggerInit` with fuel ≥ 1 on an uninitialized object, it becomes
    initialized. -/
private lemma triggerInit_sets_initialized (P : Program) (fuel : Nat)
    (s : State) (o : ObjName)
    (hUninit : s.objState o = .uninitialized) :
    (triggerInit P (fuel + 1) s o).objState o = .initialized := by
  simp only [triggerInit, hUninit]
  cases P.findObj o with
  | none => simp [State.setObjState_objState_self]
  | some obj => simp [State.setObjState_objState_self]

/-- `triggerInit` with fuel ≥ 1 makes an object not uninitialized. -/
private lemma triggerInit_not_uninit (P : Program) (fuel : Nat)
    (s : State) (o : ObjName) :
    (triggerInit P (fuel + 1) s o).objState o ≠ .uninitialized := by
  cases hSt : s.objState o with
  | uninitialized =>
    rw [triggerInit_sets_initialized P fuel s o hSt]; exact ObjState.noConfusion
  | initializing =>
    rw [triggerInit_initializing P (fuel + 1) s o hSt, hSt]; exact ObjState.noConfusion
  | initialized =>
    rw [triggerInit_initialized P (fuel + 1) s o hSt, hSt]; exact ObjState.noConfusion

/-! ## WellFormed Helper: findObj for program objects -/

/-- Under WellFormed (distinct names), if o ∈ P.objNames then findObj o ≠ none. -/
private lemma findObj_of_mem_objNames (P : Program) (o : ObjName)
    (ho : o ∈ P.objNames) : P.findObj o ≠ none := by
  simp only [Program.findObj, Program.objNames] at ho ⊢
  obtain ⟨obj, hObj, rfl⟩ := List.mem_map.mp ho
  intro h
  rw [List.find?_eq_none] at h
  exact absurd (by simp : (obj.name == obj.name) = true) (h obj hObj)

/-! ## Forward Agreement: Fuel-Based → Small-Step

The main mutual induction theorem. We induct on `n` with the condition
`uninitCount s P ≤ n`, using `fuel = n + 1`. This ensures sufficient
fuel at every nesting level.

Under `WellFormed`, property accesses only refer to program objects.
At the base case (n = 0), all program objects are already initialized
or initializing, so no nested triggers are needed.

The evalAndWrite agreement is stated with an accumulator `val`:
starting from `evalAndWrite o p accesses val remaining`, we reach the
state where all accesses are processed and the accumulated value
(combining `val` with the read results) is written. -/

/-- Forward agreement for all three mutual functions, plus evalAndWrite
    with an accumulator. -/
private theorem forward_mutual (P : Program) (_hWF : P.WellFormed) (n : Nat) :
    -- (1) triggerInit at fuel n+1 agrees
    (∀ s o rest, uninitCount s P ≤ n →
      ∃ N, (steps P ⟨s, .trigger o :: rest⟩ N).1 =
        ⟨triggerInit P (n + 1) s o, rest⟩) ∧
    -- (2) evalAndWrite with accumulator at fuel n+1 agrees
    (∀ s ow pw accesses val remaining rest, uninitCount s P ≤ n →
      ∃ N, (steps P ⟨s, .evalAndWrite ow pw accesses val remaining :: rest⟩ N).1 =
        ⟨(evalInit P (n + 1) s accesses).1.writeProperty ow pw
           (combineVal val (evalInit P (n + 1) s accesses).2),
         .initObj ow remaining :: rest⟩) ∧
    -- (3) initProps at fuel n+1 agrees
    (∀ s o props rest, uninitCount s P ≤ n →
      ∃ N, (steps P ⟨s, .initObj o props :: rest⟩ N).1 =
        ⟨(initProps P (n + 1) s o props).setObjState o .initialized,
         rest⟩) := by
  induction n with
  | zero =>
    -- Define h_eval_base first (used by both h_trig_base and h_init_base)
    have h_eval_base : ∀ s ow pw accesses val remaining rest, uninitCount s P ≤ 0 →
        ∃ N, (steps P ⟨s, .evalAndWrite ow pw accesses val remaining :: rest⟩ N).1 =
          ⟨(evalInit P 1 s accesses).1.writeProperty ow pw
             (combineVal val (evalInit P 1 s accesses).2),
           .initObj ow remaining :: rest⟩ := by
      intro s ow pw accesses val remaining rest hUC
      induction accesses generalizing s val with
      | nil =>
        simp [evalInit, combineVal_proper_right]
        exact ⟨1, steps_one_fst P _ _ _
          (step_evalAndWrite_done P s ow pw val remaining rest)⟩
      | cons acc restAccesses ih =>
        obtain ⟨o', p'⟩ := acc
        simp only [evalInit]
        cases hSt : s.objState o' with
        | uninitialized =>
          -- o' is uninit, but uninitCount = 0, so o' ∉ P.objNames
          -- check if findObj o' exists
          cases hFind : P.findObj o' with
          | some obj =>
            exfalso
            exact uninitCount_zero_not_uninit s P (Nat.le_zero.mp hUC) o'
              (findObj_mem_objNames P o' obj hFind) hSt
          | none =>
            -- Push trigger, which immediately does uninit-not-found
            have hPush := step_evalAndWrite_access_uninit P s ow pw o' p'
              restAccesses val remaining rest hSt
            have hTrig := step_trigger_uninit_not_found P s o'
              (.evalAndWrite ow pw ((o', p') :: restAccesses) val remaining :: rest) hSt hFind
            -- triggerInit P 1 s o' = the resulting state
            have hTrigEq : triggerInit P 1 s o' =
                (s.setObjState o' .initializing).setObjState o' .initialized := by
              simp [triggerInit, hSt, hFind]
            -- After trigger, o' is no longer uninit
            have hNotUninit : (triggerInit P 1 s o').objState o' ≠ .uninitialized := by
              rw [hTrigEq]; simp [State.setObjState_objState_self]
            -- Now step processes the access
            have hRead := step_evalAndWrite_access_not_uninit P
              (triggerInit P 1 s o') ow pw o' p'
              restAccesses val remaining rest hNotUninit
            -- Rewrite hTrig to use triggerInit instead of the concrete state
            rw [← hTrigEq] at hTrig
            -- uninitCount bound
            have hUC' : uninitCount (triggerInit P 1 s o') P ≤ 0 := by
              calc uninitCount (triggerInit P 1 s o') P
                  ≤ uninitCount s P := uninitCount_triggerInit_le P 1 s o'
                _ ≤ 0 := hUC
            -- IH for restAccesses
            obtain ⟨N₃, hN₃⟩ := ih (triggerInit P 1 s o')
              (combineVal val (match (triggerInit P 1 s o').store o' p' with
                | some rv => rv | none => .poison))
              hUC'
            -- Compose: push + trigger + read + rest
            exact ⟨1 + 1 + 1 + N₃, by
              rw [steps_add_fst, steps_add_fst, steps_add_fst,
                  steps_one_fst P _ _ _ hPush,
                  steps_one_fst P _ _ _ hTrig,
                  steps_one_fst P _ _ _ hRead, hN₃]
              congr 1; congr 1
              exact (combine_value_goal val ((triggerInit P 1 s o').store o' p')
                (evalInit P 1 (triggerInit P 1 s o') restAccesses).2).symm⟩
        | initializing =>
          rw [triggerInit_initializing P 1 s o' hSt]
          have hRead := step_evalAndWrite_access_not_uninit P s ow pw o' p'
            restAccesses val remaining rest (by rw [hSt]; exact ObjState.noConfusion)
          obtain ⟨N₂, hN₂⟩ := ih s
            (combineVal val (match s.store o' p' with | some rv => rv | none => .poison))
            hUC
          exact ⟨1 + N₂, by
            rw [steps_add_fst,
                steps_one_fst P _ _ _ hRead, hN₂]
            congr 1; congr 1
            exact (combine_value_goal val (s.store o' p')
              (evalInit P 1 s restAccesses).2).symm⟩
        | initialized =>
          rw [triggerInit_initialized P 1 s o' hSt]
          have hRead := step_evalAndWrite_access_not_uninit P s ow pw o' p'
            restAccesses val remaining rest (by rw [hSt]; exact ObjState.noConfusion)
          obtain ⟨N₂, hN₂⟩ := ih s
            (combineVal val (match s.store o' p' with | some rv => rv | none => .poison))
            hUC
          exact ⟨1 + N₂, by
            rw [steps_add_fst,
                steps_one_fst P _ _ _ hRead, hN₂]
            congr 1; congr 1
            exact (combine_value_goal val (s.store o' p')
              (evalInit P 1 s restAccesses).2).symm⟩
    refine ⟨?_, h_eval_base, ?_⟩
    -- (1) triggerInit P 1
    · intro s o rest hUC
      simp only [triggerInit]
      cases hObjSt : s.objState o with
      | initializing =>
        exact ⟨1, steps_one_fst P _ _ _
          (step_trigger_not_uninit P s o .initializing rest hObjSt (by decide))⟩
      | initialized =>
        exact ⟨1, steps_one_fst P _ _ _
          (step_trigger_not_uninit P s o .initialized rest hObjSt (by decide))⟩
      | uninitialized =>
        cases hFind : P.findObj o with
        | some obj =>
          exfalso
          exact uninitCount_zero_not_uninit s P (Nat.le_zero.mp hUC) o
            (findObj_mem_objNames P o obj hFind) hObjSt
        | none =>
          exact ⟨1, steps_one_fst P _ _ _
            (step_trigger_uninit_not_found P s o rest hObjSt hFind)⟩
    -- (3) initProps P 1
    · intro s o props rest hUC
      induction props generalizing s with
      | nil =>
        simp [initProps]
        exact ⟨1, steps_one_fst P _ _ _ (step_initObj_nil P s o rest)⟩
      | cons prop remaining ih_props =>
        simp only [initProps]
        have hCons := step_initObj_cons P s o prop remaining rest
        obtain ⟨N₁, hN₁⟩ := h_eval_base s o prop.name prop.init .proper remaining rest hUC
        simp [combineVal_proper_left] at hN₁
        set s' := (evalInit P 1 s prop.init).1.writeProperty
          o prop.name (evalInit P 1 s prop.init).2
        have hUC' : uninitCount s' P ≤ 0 := by
          calc uninitCount s' P
              = uninitCount (evalInit P 1 s prop.init).1 P := by
                    rw [uninitCount_writeProperty]
            _ ≤ uninitCount s P := uninitCount_evalInit_le P 1 s prop.init
            _ ≤ 0 := hUC
        obtain ⟨N₂, hN₂⟩ := ih_props s' hUC'
        exact ⟨1 + N₁ + N₂, by
          rw [steps_add_fst, steps_add_fst,
              steps_one_fst P _ _ _ hCons, hN₁]
          exact hN₂⟩
  | succ n ih =>
    obtain ⟨ih_trig, ih_eval, ih_init⟩ := ih
    have h_trig : ∀ s o rest, uninitCount s P ≤ n + 1 →
        ∃ N, (steps P ⟨s, .trigger o :: rest⟩ N).1 =
          ⟨triggerInit P (n + 2) s o, rest⟩ := by
      intro s o rest hUC
      simp only [triggerInit]
      cases hObjSt : s.objState o with
      | initializing =>
        exact ⟨1, steps_one_fst P _ _ _
          (step_trigger_not_uninit P s o .initializing rest hObjSt (by decide))⟩
      | initialized =>
        exact ⟨1, steps_one_fst P _ _ _
          (step_trigger_not_uninit P s o .initialized rest hObjSt (by decide))⟩
      | uninitialized =>
        cases hFind : P.findObj o with
        | none =>
          exact ⟨1, steps_one_fst P _ _ _
            (step_trigger_uninit_not_found P s o rest hObjSt hFind)⟩
        | some obj =>
          have ho := findObj_mem_objNames P o obj hFind
          have hUC' : uninitCount (s.setObjState o .initializing) P ≤ n := by
            have hlt := uninitCount_setObjState_initializing_lt s P o ho hObjSt
            omega
          obtain ⟨N₂, hN₂⟩ := ih_init (s.setObjState o .initializing) o
            obj.props rest hUC'
          exact ⟨1 + N₂, by
            rw [steps_add_fst, steps_one_fst P _ _ _
              (step_trigger_uninit_found P s o obj rest hObjSt hFind)]
            exact hN₂⟩
    have h_eval : ∀ s ow pw accesses val remaining rest, uninitCount s P ≤ n + 1 →
        ∃ N, (steps P ⟨s, .evalAndWrite ow pw accesses val remaining :: rest⟩ N).1 =
          ⟨(evalInit P (n + 2) s accesses).1.writeProperty ow pw
             (combineVal val (evalInit P (n + 2) s accesses).2),
           .initObj ow remaining :: rest⟩ := by
      intro s ow pw accesses val remaining rest hUC
      induction accesses generalizing s val with
      | nil =>
        simp [evalInit, combineVal_proper_right]
        exact ⟨1, steps_one_fst P _ _ _
          (step_evalAndWrite_done P s ow pw val remaining rest)⟩
      | cons acc restAccesses ih =>
        obtain ⟨o', p'⟩ := acc
        simp only [evalInit]
        cases hSt : s.objState o' with
        | uninitialized =>
          -- Push trigger for o'
          have hPush := step_evalAndWrite_access_uninit P s ow pw o' p'
            restAccesses val remaining rest hSt
          -- Use h_trig to trigger o'
          obtain ⟨N₁, hN₁⟩ := h_trig s o'
            (.evalAndWrite ow pw ((o', p') :: restAccesses) val remaining :: rest) hUC
          -- After trigger, o' is not uninit
          set s₁ := triggerInit P (n + 2) s o'
          have hNotUninit : s₁.objState o' ≠ .uninitialized :=
            triggerInit_not_uninit P (n + 1) s o'
          -- Step processes the access (read)
          have hRead := step_evalAndWrite_access_not_uninit P s₁ ow pw o' p'
            restAccesses val remaining rest hNotUninit
          -- IH for restAccesses
          have hUC' : uninitCount s₁ P ≤ n + 1 := by
            calc uninitCount s₁ P ≤ uninitCount s P := uninitCount_triggerInit_le P (n + 2) s o'
              _ ≤ n + 1 := hUC
          obtain ⟨N₃, hN₃⟩ := ih s₁
            (combineVal val (match s₁.store o' p' with | some rv => rv | none => .poison))
            hUC'
          exact ⟨1 + N₁ + 1 + N₃, by
            rw [steps_add_fst, steps_add_fst, steps_add_fst,
                steps_one_fst P _ _ _ hPush, hN₁,
                steps_one_fst P _ _ _ hRead, hN₃]
            congr 1; congr 1
            exact (combine_value_goal val (s₁.store o' p')
              (evalInit P (n + 2) s₁ restAccesses).2).symm⟩
        | initializing =>
          rw [triggerInit_initializing P (n + 2) s o' hSt]
          have hRead := step_evalAndWrite_access_not_uninit P s ow pw o' p'
            restAccesses val remaining rest (by rw [hSt]; exact ObjState.noConfusion)
          obtain ⟨N₂, hN₂⟩ := ih s
            (combineVal val (match s.store o' p' with | some rv => rv | none => .poison))
            hUC
          exact ⟨1 + N₂, by
            rw [steps_add_fst,
                steps_one_fst P _ _ _ hRead, hN₂]
            congr 1; congr 1
            exact (combine_value_goal val (s.store o' p')
              (evalInit P (n + 2) s restAccesses).2).symm⟩
        | initialized =>
          rw [triggerInit_initialized P (n + 2) s o' hSt]
          have hRead := step_evalAndWrite_access_not_uninit P s ow pw o' p'
            restAccesses val remaining rest (by rw [hSt]; exact ObjState.noConfusion)
          obtain ⟨N₂, hN₂⟩ := ih s
            (combineVal val (match s.store o' p' with | some rv => rv | none => .poison))
            hUC
          exact ⟨1 + N₂, by
            rw [steps_add_fst,
                steps_one_fst P _ _ _ hRead, hN₂]
            congr 1; congr 1
            exact (combine_value_goal val (s.store o' p')
              (evalInit P (n + 2) s restAccesses).2).symm⟩
    have h_init : ∀ s o props rest, uninitCount s P ≤ n + 1 →
        ∃ N, (steps P ⟨s, .initObj o props :: rest⟩ N).1 =
          ⟨(initProps P (n + 2) s o props).setObjState o .initialized,
           rest⟩ := by
      intro s o props rest hUC
      induction props generalizing s with
      | nil =>
        simp [initProps]
        exact ⟨1, steps_one_fst P _ _ _ (step_initObj_nil P s o rest)⟩
      | cons prop remaining ih_props =>
        simp only [initProps]
        have hCons := step_initObj_cons P s o prop remaining rest
        obtain ⟨N₁, hN₁⟩ := h_eval s o prop.name prop.init .proper remaining rest hUC
        simp [combineVal_proper_left] at hN₁
        set s' := (evalInit P (n + 2) s prop.init).1.writeProperty
          o prop.name (evalInit P (n + 2) s prop.init).2
        have hUC' : uninitCount s' P ≤ n + 1 := by
          calc uninitCount s' P
              = uninitCount (evalInit P (n + 2) s prop.init).1 P := by
                    rw [uninitCount_writeProperty]
            _ ≤ uninitCount s P := uninitCount_evalInit_le P (n + 2) s prop.init
            _ ≤ n + 1 := hUC
        obtain ⟨N₂, hN₂⟩ := ih_props s' hUC'
        exact ⟨1 + N₁ + N₂, by
          rw [steps_add_fst, steps_add_fst,
              steps_one_fst P _ _ _ hCons, hN₁]
          exact hN₂⟩
    exact ⟨h_trig, h_eval, h_init⟩

/-! ## Forward Agreement: Main Theorems -/

/-- The `evalAndWrite` accumulator agreement: small-step execution of
    `evalAndWrite` reaches the same state as `evalInit` with the given
    accumulator value. (Part 2 of `forward_mutual`.) -/
private theorem evalAndWrite_reaches_steps (P : Program) (hWF : P.WellFormed)
    (s : State) (ow : ObjName) (pw : PropName) (accesses : List PropAccess)
    (val : Value) (remaining : List PropDecl) (rest : List Frame) (n : Nat)
    (hUC : uninitCount s P ≤ n) :
    ∃ N, (steps P ⟨s, .evalAndWrite ow pw accesses val remaining :: rest⟩ N).1 =
      ⟨(evalInit P (n + 1) s accesses).1.writeProperty ow pw
         (combineVal val (evalInit P (n + 1) s accesses).2),
       .initObj ow remaining :: rest⟩ :=
  (forward_mutual P hWF n).2.1 s ow pw accesses val remaining rest hUC

/-- The `initProps` agreement: small-step execution of `initObj` reaches
    the same state as `initProps` followed by `setObjState .initialized`.
    (Part 3 of `forward_mutual`.) -/
private theorem initProps_reaches_steps (P : Program) (hWF : P.WellFormed)
    (s : State) (o : ObjName) (props : List PropDecl) (rest : List Frame)
    (n : Nat) (hUC : uninitCount s P ≤ n) :
    ∃ N, (steps P ⟨s, .initObj o props :: rest⟩ N).1 =
      ⟨(initProps P (n + 1) s o props).setObjState o .initialized,
       rest⟩ :=
  (forward_mutual P hWF n).2.2 s o props rest hUC

/-- The fuel-based `triggerInit` result is reachable by small-step execution,
    provided `fuel ≥ uninitCount s P + 1`. -/
theorem triggerInit_reaches_steps (P : Program) (hWF : P.WellFormed)
    (s : State) (o : ObjName) (rest : List Frame) (n : Nat)
    (hUC : uninitCount s P ≤ n) :
    ∃ N, (steps P ⟨s, .trigger o :: rest⟩ N).1 =
      ⟨triggerInit P (n + 1) s o, rest⟩ :=
  (forward_mutual P hWF n).1 s o rest hUC

/-! ## Backward Agreement: Small-Step → Fuel-Based -/

/-- Execution from a terminal (empty stack) config is a no-op. -/
private lemma step_empty (P : Program) (s : State) (n : Nat) :
    (steps P ⟨s, []⟩ n).1 = ⟨s, []⟩ := by
  induction n with
  | zero => simp [steps]
  | succ n => simp [steps, step]

/-- If `m` steps reach an empty stack, then any `n ≥ m` steps reach the
    same state (further steps are no-ops). -/
private lemma steps_ge_of_terminal (P : Program) (c : Config) (m n : Nat)
    (s : State)
    (hm : (steps P c m).1 = ⟨s, []⟩) (hmn : m ≤ n) :
    (steps P c n).1 = ⟨s, []⟩ := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hmn
  rw [steps_add_fst, hm, step_empty]

/-- Backward direction for `rest = []`: if small-step execution of a single
    trigger reaches a terminal state, some fuel level of `triggerInit`
    produces that state. -/
theorem steps_reaches_triggerInit (P : Program) (hWF : P.WellFormed)
    (s : State) (o : ObjName) (N : Nat) (s' : State)
    (h : (steps P ⟨s, [.trigger o]⟩ N).1 = ⟨s', []⟩) :
    ∃ fuel, triggerInit P fuel s o = s' := by
  have ⟨N₀, hN₀⟩ := triggerInit_reaches_steps P hWF s o [] (uninitCount s P) (Nat.le_refl _)
  have hN := steps_ge_of_terminal P _ N (max N N₀) s' h (Nat.le_max_left _ _)
  have hN₀' := steps_ge_of_terminal P _ N₀ (max N N₀)
    (triggerInit P (uninitCount s P + 1) s o) hN₀ (Nat.le_max_right _ _)
  exact ⟨uninitCount s P + 1, (Config.mk.inj (hN.symm.trans hN₀')).1.symm⟩

end TAPL.StaticInit
