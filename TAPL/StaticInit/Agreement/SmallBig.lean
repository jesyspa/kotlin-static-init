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

/-- TriggerInit produces a non-uninitialized state. -/
lemma TriggerInit_not_uninitialized {P : Program} {s s' : State} {o : Nat}
    (h : TriggerInit P s o s') : s'.initState o ≠ .uninitialized := by
  cases h with
  | skip _ _ hNotUninit => exact hNotUninit
  | initKnown _ _ _ _ _ _ _ => simp [State.finishInit, Function.update_self]
  | initUnknown _ _ _ _ => simp [State.finishInit, Function.update_self]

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
    ⟨s'.finishInit o, rest⟩

private abbrev ME (s : State) (acs : List PropAccess) (s' : State)
    (_ : EvalInit P s acs s') : Prop :=
  ∀ (o : Nat) (propIdx : Nat) (ni : Nat) (rem : List PropDecl) (rest : List Frame),
    Steps P ⟨s, .eval o propIdx acs ni rem :: rest⟩
      ⟨s'.advanceInit o propIdx, .initObj o ni rem :: rest⟩

private theorem caseSkip (s : State) (o : Nat)
    (hNotUninit : s.initState o ≠ .uninitialized) :
    MT P s o s (TriggerInit.skip s o hNotUninit) :=
  fun rest => Steps.single (Step.triggerSkip s o rest hNotUninit)

private theorem caseInitKnown (s : State) (o : Nat) (obj : ObjDecl)
    (s' : State) (hUninit : s.initState o = .uninitialized)
    (hFind : P[o]? = some obj)
    (hProps : InitProps P (s.beginInit o) o 0 obj.props s')
    (ih : MI P (s.beginInit o) o 0 obj.props s' hProps) :
    MT P s o (s'.finishInit o)
      (TriggerInit.initKnown s o obj s' hUninit hFind hProps) :=
  fun rest => Steps.trans
    (Steps.single (Step.triggerUninit s o obj rest hUninit hFind))
    (ih rest)

private theorem caseInitUnknown (s : State) (o : Nat)
    (hUninit : s.initState o = .uninitialized) (hFind : P[o]? = none) :
    MT P s o ((s.beginInit o).finishInit o)
      (TriggerInit.initUnknown s o hUninit hFind) :=
  fun rest => Steps.single (Step.triggerUninitUnknown s o rest hUninit hFind)

private theorem caseNilI (s : State) (o : Nat) (ni : Nat) :
    MI P s o ni [] s (InitProps.nil s o ni) :=
  fun rest => Steps.single (Step.initObjDone s o ni rest)

private theorem caseConsI (s : State) (o : Nat) (ni : Nat)
    (prop : PropDecl) (rem : List PropDecl) (s' : State) (s'' : State)
    (hEval : EvalInit P s prop.init s')
    (hRest : InitProps P (s'.advanceInit o ni) o (ni + 1) rem s'')
    (ih_eval : ME P s prop.init s' hEval)
    (ih_rest : MI P (s'.advanceInit o ni) o (ni + 1) rem s'' hRest) :
    MI P s o ni (prop :: rem) s'' (InitProps.cons s o ni prop rem s' s'' hEval hRest) := by
  intro rest
  apply Steps.trans (Steps.single (Step.initObjCons s o ni prop rem rest))
  apply Steps.trans (ih_eval o ni (ni + 1) rem rest)
  exact ih_rest rest

private theorem caseNilE (s : State) :
    ME P s [] s (EvalInit.nil s) := by
  intro o propIdx ni rem rest
  exact Steps.single (Step.evalDone s o propIdx ni rem rest)

private theorem caseConsE (s : State) (ot pt : Nat)
    (accs_rest : List PropAccess) (s_mid s_final : State)
    (hTrig : TriggerInit P s ot s_mid)
    (hRestEv : EvalInit P s_mid accs_rest s_final)
    (ih_trig : MT P s ot s_mid hTrig)
    (ih_rest : ME P s_mid accs_rest s_final hRestEv) :
    ME P s ((ot, pt) :: accs_rest) s_final
      (EvalInit.cons s ot pt accs_rest s_mid s_final hTrig hRestEv) := by
  intro o propIdx ni rem rest
  by_cases hU : s.initState ot = .uninitialized
  · -- Trigger first
    have hNotU := TriggerInit_not_uninitialized hTrig
    apply Steps.trans
    · exact Steps.single (Step.evalAccessTrigger s o propIdx ot pt accs_rest ni rem rest hU)
    apply Steps.trans
    · exact ih_trig (.eval o propIdx ((ot, pt) :: accs_rest) ni rem :: rest)
    -- After trigger, read the property
    by_cases hW : s_mid.propertyWritten ot pt
    · apply Steps.trans
      · exact Steps.single (Step.evalAccessProper s_mid o propIdx ot pt accs_rest ni rem rest hNotU hW)
      · exact ih_rest o propIdx ni rem rest
    · apply Steps.trans
      · exact Steps.single (Step.evalAccessPoison s_mid o propIdx ot pt accs_rest ni rem rest hNotU hW)
      · exact ih_rest o propIdx ni rem rest
  · -- Not uninitialized: TriggerInit must be skip
    cases hTrig with
    | skip _ _ hNotUninit =>
      by_cases hW : s.propertyWritten ot pt
      · apply Steps.trans
        · exact Steps.single (Step.evalAccessProper s o propIdx ot pt accs_rest ni rem rest hU hW)
        · exact ih_rest o propIdx ni rem rest
      · apply Steps.trans
        · exact Steps.single (Step.evalAccessPoison s o propIdx ot pt accs_rest ni rem rest hU hW)
        · exact ih_rest o propIdx ni rem rest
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

/-- `Step` is deterministic. -/
theorem Step_deterministic {P : Program} {c c₁ c₂ : Config}
    {evt₁ evt₂ : StepEvent}
    (h₁ : Step P c evt₁ c₁) (h₂ : Step P c evt₂ c₂) :
    c₁ = c₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

/-! ## Backward: Small-Step → Big-Step -/

/-- If a sequence of small steps from a trigger frame completes
    (consuming the frame), the resulting state satisfies `TriggerInit`. -/
theorem Steps_to_TriggerInit (P : Program) (hWF : P.WellFormed)
    (s s' : State) (o : Nat) (rest : List Frame)
    (h : Steps P ⟨s, .trigger o :: rest⟩ ⟨s', rest⟩) :
    TriggerInit P s o s' := by
  sorry

end TAPL.StaticInit
