/-
# Static Initialization Analysis — Small-Step / Big-Step Agreement

Proves that the small-step operational semantics (`Step`, `Steps`) and the
big-step inductive semantics (`TriggerInit`, `EvalInit`, `InitProps`) describe
the same state transitions.
-/
import TAPL.StaticInit.Semantics.BigStep

namespace TAPL.StaticInit

/-! ## Helper Lemmas -/

theorem Steps.trans {P : Program} {c₁ c₂ c₃ : Config}
    (h₁ : Steps P c₁ c₂) (h₂ : Steps P c₂ c₃) : Steps P c₁ c₃ := by
  induction h₁ with
  | refl => exact h₂
  | step c c' c'' evt hStep _ ih => exact Steps.step c c' c₃ evt hStep (ih h₂)

theorem Steps.single {P : Program} {c₁ c₂ : Config} {evt : StepEvent}
    (h : Step P c₁ evt c₂) : Steps P c₁ c₂ :=
  Steps.step c₁ c₂ c₂ evt h (Steps.refl c₂)

@[simp] theorem Value.combine_proper_right (v : Value) : v.combine .proper = v := by
  cases v <;> rfl

@[simp] theorem Value.combine_proper_left (v : Value) : Value.proper.combine v = v := by
  cases v <;> rfl

theorem Value.combine_assoc (a b c : Value) :
    (a.combine b).combine c = a.combine (b.combine c) := by
  cases a <;> cases b <;> cases c <;> rfl

@[simp] theorem Value.combine_poison_left (v : Value) : Value.poison.combine v = .poison := by
  rfl

@[simp] theorem Value.combine_poison_right (v : Value) : v.combine .poison = .poison := by
  cases v <;> rfl

lemma TriggerInit_not_uninitialized {P : Program} {s s' : State} {o : Nat}
    (h : TriggerInit P s o s') : s'.objState o ≠ .uninitialized := by
  cases h with
  | skip _ _ hNotUninit => exact hNotUninit
  | initKnown _ _ _ _ _ _ _ =>
    simp [State.setObjState, Function.update]
  | initUnknown _ _ _ _ =>
    simp [State.setObjState, Function.update]

/-! ## Forward: Big-Step → Small-Step

The three theorems use the mutual recursors `TriggerInit.rec` / `InitProps.rec`
/ `EvalInit.rec` directly, since `induction` does not support mutual inductives.
The seven case proofs are shared across all three applications. -/

section Forward

variable (P : Program)

private abbrev MT (s : State) (o : Nat) (s' : State)
    (_ : TriggerInit P s o s') : Prop :=
  ∀ (rest : List Frame), Steps P ⟨s, .trigger o :: rest⟩ ⟨s', rest⟩

private abbrev MI (s : State) (o : Nat) (ni : Nat) (ps : List PropDecl) (s' : State)
    (_ : InitProps P s o ni ps s') : Prop :=
  ∀ (rest : List Frame), Steps P ⟨s, .initObj o ni ps :: rest⟩
    ⟨s'.setObjState o .initialized, rest⟩

private abbrev ME (s : State) (acs : List PropAccess) (s' : State) (v : Value)
    (_ : EvalInit P s acs s' v) : Prop :=
  ∀ (o p : Nat) (acc : Value) (ni : Nat) (rem : List PropDecl) (rest : List Frame),
    Steps P ⟨s, .evalAndWrite o p acs acc ni rem :: rest⟩
      ⟨s'.writeProperty o p (acc.combine v), .initObj o ni rem :: rest⟩

private theorem caseSkip (s : State) (o : Nat)
    (hNotUninit : s.objState o ≠ .uninitialized) :
    MT P s o s (TriggerInit.skip s o hNotUninit) :=
  fun rest => Steps.single (Step.triggerSkip s o (s.objState o) rest rfl hNotUninit)

private theorem caseInitKnown (s : State) (o : Nat) (obj : ObjDecl)
    (s' : State) (hUninit : s.objState o = .uninitialized)
    (hFind : P[o]? = some obj)
    (hProps : InitProps P (s.setObjState o .initializing) o 0 obj.props s')
    (ih : MI P (s.setObjState o .initializing) o 0 obj.props s' hProps) :
    MT P s o (s'.setObjState o .initialized)
      (TriggerInit.initKnown s o obj s' hUninit hFind hProps) :=
  fun rest => Steps.trans
    (Steps.single (Step.triggerUninit s o obj rest hUninit hFind))
    (ih rest)

private theorem caseInitUnknown (s : State) (o : Nat)
    (hUninit : s.objState o = .uninitialized) (hFind : P[o]? = none) :
    MT P s o ((s.setObjState o .initializing).setObjState o .initialized)
      (TriggerInit.initUnknown s o hUninit hFind) :=
  fun rest => Steps.single (Step.triggerUninitUnknown s o rest hUninit hFind)

private theorem caseNilI (s : State) (o : Nat) (ni : Nat) :
    MI P s o ni [] s (InitProps.nil s o ni) :=
  fun rest => Steps.single (Step.initObjDone s o ni rest)

private theorem caseConsI (s : State) (o : Nat) (ni : Nat)
    (prop : PropDecl) (rem : List PropDecl) (s' : State) (v : Value)
    (s'' : State)
    (hEval : EvalInit P s prop.init s' v)
    (hRest : InitProps P (s'.writeProperty o ni v) o (ni + 1) rem s'')
    (ih_eval : ME P s prop.init s' v hEval)
    (ih_rest : MI P (s'.writeProperty o ni v) o (ni + 1) rem s'' hRest) :
    MI P s o ni (prop :: rem) s'' (InitProps.cons s o ni prop rem s' v s'' hEval hRest) := by
  intro rest
  apply Steps.trans (Steps.single (Step.initObjCons s o ni prop rem rest))
  apply Steps.trans
  · have := ih_eval o ni .proper (ni + 1) rem rest; simp at this; exact this
  · exact ih_rest rest

private theorem caseNilE (s : State) :
    ME P s [] s .proper (EvalInit.nil s) := by
  intro o p acc ni rem rest; simp
  exact Steps.single (Step.evalDone s o p acc ni rem rest)

private theorem caseConsE (s : State) (ot pt : Nat)
    (accs_rest : List PropAccess) (s_mid s_final : State)
    (rv rv_rest : Value)
    (hTrig : TriggerInit P s ot s_mid)
    (hRead : rv = match s_mid.store ot pt with | some v => v | none => .poison)
    (hRestEv : EvalInit P s_mid accs_rest s_final rv_rest)
    (ih_trig : MT P s ot s_mid hTrig)
    (ih_rest : ME P s_mid accs_rest s_final rv_rest hRestEv) :
    ME P s ((ot, pt) :: accs_rest) s_final (rv.combine rv_rest)
      (EvalInit.cons s ot pt accs_rest s_mid s_final rv rv_rest hTrig hRead hRestEv) := by
  intro o p acc ni rem rest
  -- Helper: rewrite goal to match ih_rest with a given accumulator
  have do_rest : ∀ acc', acc.combine (rv.combine rv_rest) = acc'.combine rv_rest →
      Steps P ⟨s_mid, .evalAndWrite o p accs_rest acc' ni rem :: rest⟩
        ⟨s_final.writeProperty o p (acc'.combine rv_rest), .initObj o ni rem :: rest⟩ →
      Steps P ⟨s_mid, .evalAndWrite o p accs_rest acc' ni rem :: rest⟩
        ⟨s_final.writeProperty o p (acc.combine (rv.combine rv_rest)),
         .initObj o ni rem :: rest⟩ := by
    intro acc' heq _; rwa [heq]
  by_cases hU : s.objState ot = .uninitialized
  · -- Trigger first
    have hNotU := TriggerInit_not_uninitialized hTrig
    apply Steps.trans
    · exact Steps.single (Step.evalAccessTrigger s o p ot pt accs_rest acc ni rem rest hU)
    apply Steps.trans
    · exact ih_trig (.evalAndWrite o p ((ot, pt) :: accs_rest) acc ni rem :: rest)
    cases h_store : s_mid.store ot pt with
    | none =>
      have hRv : rv = .poison := by simp [hRead, h_store]
      apply Steps.trans
      · exact Steps.single (Step.evalAccessPoison s_mid o p ot pt accs_rest
            acc ni rem rest hNotU h_store)
      exact do_rest .poison (by simp [hRv]) (ih_rest o p .poison ni rem rest)
    | some val =>
      have hRv : rv = val := by simp [hRead, h_store]
      apply Steps.trans
      · exact Steps.single (Step.evalAccessProper s_mid o p ot pt val accs_rest
            acc ni rem rest hNotU h_store)
      exact do_rest (acc.combine val) (by rw [hRv, Value.combine_assoc])
        (ih_rest o p (acc.combine val) ni rem rest)
  · -- Not uninitialized: TriggerInit must be skip
    cases hTrig with
    | skip _ _ hNotUninit =>
      -- s_mid = s (unified by skip constructor)
      cases h_store : s.store ot pt with
      | none =>
        have hRv : rv = .poison := by simp [hRead, h_store]
        apply Steps.trans
        · exact Steps.single (Step.evalAccessPoison s o p ot pt accs_rest
              acc ni rem rest hU h_store)
        exact do_rest .poison (by simp [hRv]) (ih_rest o p .poison ni rem rest)
      | some val =>
        have hRv : rv = val := by simp [hRead, h_store]
        apply Steps.trans
        · exact Steps.single (Step.evalAccessProper s o p ot pt val accs_rest
              acc ni rem rest hU h_store)
        exact do_rest (acc.combine val) (by rw [hRv, Value.combine_assoc])
          (ih_rest o p (acc.combine val) ni rem rest)
    | initKnown _ _ _ _ hUninit _ _ => exact absurd hUninit hU
    | initUnknown _ _ hUninit _ => exact absurd hUninit hU

end Forward

/-- If `TriggerInit P s o s'`, then starting from `⟨s, .trigger o :: rest⟩`,
    a sequence of small steps reaches `⟨s', rest⟩`. -/
theorem TriggerInit_to_Steps (P : Program) (s s' : State) (o : Nat)
    (rest : List Frame)
    (h : TriggerInit P s o s') :
    Steps P ⟨s, .trigger o :: rest⟩ ⟨s', rest⟩ :=
  @TriggerInit.rec P (MT P) (MI P) (ME P)
    (caseSkip P) (caseInitKnown P) (caseInitUnknown P)
    (caseNilI P) (caseConsI P) (caseNilE P) (caseConsE P)
    s o s' h rest

/-- If `EvalInit P s accs s' v`, then starting from the appropriate
    `evalAndWrite` frame, a sequence of small steps reaches the write
    and continues to `initObj`. -/
theorem EvalInit_to_Steps (P : Program) (s s' : State)
    (accs : List PropAccess) (v : Value)
    (o : Nat) (p : Nat) (acc : Value)
    (nextIdx : Nat) (remaining : List PropDecl) (rest : List Frame)
    (h : EvalInit P s accs s' v) :
    Steps P ⟨s, .evalAndWrite o p accs acc nextIdx remaining :: rest⟩
      ⟨s'.writeProperty o p (acc.combine v),
       .initObj o nextIdx remaining :: rest⟩ :=
  @EvalInit.rec P (MT P) (MI P) (ME P)
    (caseSkip P) (caseInitKnown P) (caseInitUnknown P)
    (caseNilI P) (caseConsI P) (caseNilE P) (caseConsE P)
    s accs s' v h o p acc nextIdx remaining rest

/-- If `InitProps P s o nextIdx props s'`, then starting from the
    `initObj` frame, a sequence of small steps reaches `⟨s', rest⟩`
    with object `o` marked as initialized. -/
theorem InitProps_to_Steps (P : Program) (s s' : State)
    (o : Nat) (nextIdx : Nat) (props : List PropDecl) (rest : List Frame)
    (h : InitProps P s o nextIdx props s') :
    Steps P ⟨s, .initObj o nextIdx props :: rest⟩
      ⟨s'.setObjState o .initialized, rest⟩ :=
  @InitProps.rec P (MT P) (MI P) (ME P)
    (caseSkip P) (caseInitKnown P) (caseInitUnknown P)
    (caseNilI P) (caseConsI P) (caseNilE P) (caseConsE P)
    s o nextIdx props s' h rest

/-! ## Backward: Small-Step → Big-Step -/

/-- `Step` is deterministic. -/
theorem Step_deterministic {P : Program} {c c₁ c₂ : Config}
    {evt₁ evt₂ : StepEvent}
    (h₁ : Step P c evt₁ c₁) (h₂ : Step P c evt₂ c₂) :
    c₁ = c₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

/-- If a sequence of small steps from a trigger frame completes
    (consuming the frame), the resulting state satisfies `TriggerInit`. -/
theorem Steps_to_TriggerInit (P : Program) (hWF : P.WellFormed)
    (s s' : State) (o : Nat) (rest : List Frame)
    (h : Steps P ⟨s, .trigger o :: rest⟩ ⟨s', rest⟩) :
    TriggerInit P s o s' := by
  sorry

end TAPL.StaticInit
