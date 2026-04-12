/-
# Static Initialization Analysis — Totality and Fuel Stability

Proves that the big-step inductive semantics (`TriggerInit`, `EvalInit`,
`InitProps`) are total — every state and object admits a derivation — and
derives fuel stability: the fuel-based interpreter eventually stabilizes.

## Proof strategy

1. Define `uninitCount P s` = number of objects in `[0, P.length)` that are
   `.uninitialized` in state `s`.
2. Show `uninitCount` is bounded by `P.length` and strictly decreases through
   `TriggerInit.initKnown` (the only recursive case).
3. Prove mutual totality + monotonicity by induction on `uninitCount`.
4. Combine totality with the stable backward direction from `InterpBig.lean`
   to get fuel stability.
-/
import TAPL.StaticInit.Agreement.InterpBig

namespace TAPL.StaticInit

/-! ## List.countP Helpers -/

private theorem countP_le_of_imp {l : List α} {p q : α → Bool}
    (h : ∀ x, x ∈ l → q x = true → p x = true) :
    l.countP q ≤ l.countP p := by
  induction l with
  | nil => simp
  | cons a t ih =>
    specialize ih (fun x hx => h x (.tail a hx))
    simp only [List.countP_cons]
    by_cases hq : q a = true
    · simp [hq, h a (.head t) hq]; omega
    · simp [hq]; split <;> omega

private theorem countP_lt_of_witness {l : List α} {p q : α → Bool}
    (h_le : ∀ x, x ∈ l → q x = true → p x = true)
    {a : α} (ha : a ∈ l) (hp : p a = true) (hq : q a = false) :
    l.countP q < l.countP p := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    have mono : t.countP q ≤ t.countP p :=
      countP_le_of_imp (fun x hx => h_le x (.tail b hx))
    simp only [List.countP_cons]
    cases ha with
    | head => simp [hp, hq]; omega
    | tail _ ha' =>
      have hStrict := ih (fun x hx => h_le x (.tail b hx)) ha'
      by_cases hqb : q b = true
      · simp [hqb, h_le b (.head t) hqb]; omega
      · by_cases hpb : p b = true <;> simp [hpb, hqb] <;> omega

/-! ## Uninitialized Object Count -/

/-- Count of objects in `[0, P.length)` with `.uninitialized` state. -/
def State.uninitCount (P : Program) (s : State) : Nat :=
  (List.range P.length).countP (fun o => s.objState o == .uninitialized)

private lemma uninitCount_le_length (P : Program) (s : State) :
    s.uninitCount P ≤ P.length :=
  Nat.le_trans List.countP_le_length (by simp)

private lemma uninitCount_writeProperty (P : Program) (s : State) (o p : Nat)
    (v : Value) : (s.writeProperty o p v).uninitCount P = s.uninitCount P := by
  simp [State.uninitCount, State.writeProperty_objState]

/-- After `setObjState o st` where `st ≠ .uninitialized`, `uninitCount` does
    not increase. -/
private lemma uninitCount_setObjState_le (P : Program) (s : State) (o : Nat)
    (st : ObjState) (hSt : st ≠ .uninitialized) :
    (s.setObjState o st).uninitCount P ≤ s.uninitCount P := by
  unfold State.uninitCount
  apply countP_le_of_imp
  intro o' _ h
  simp only [beq_iff_eq] at h ⊢
  by_cases hEq : o = o'
  · subst hEq; simp [State.setObjState_objState_self] at h; exact absurd h hSt
  · rwa [State.setObjState_objState_ne _ _ _ _ hEq] at h

/-- When `o < P.length` and `s.objState o = .uninitialized`, setting `o` to
    `.initializing` strictly decreases `uninitCount`. -/
private lemma uninitCount_setObjState_initializing_lt (P : Program) (s : State)
    (o : Nat) (hLt : o < P.length) (hU : s.objState o = .uninitialized) :
    (s.setObjState o .initializing).uninitCount P < s.uninitCount P := by
  unfold State.uninitCount
  apply countP_lt_of_witness
  · -- monotonicity: new predicate implies old predicate
    intro o' _ h
    simp only [beq_iff_eq] at h ⊢
    by_cases hEq : o = o'
    · subst hEq; simp [State.setObjState_objState_self] at h
    · rwa [State.setObjState_objState_ne _ _ _ _ hEq] at h
  · -- witness: o is in range
    exact List.mem_range.mpr hLt
  · -- o was counted before
    simp [hU]
  · -- o is not counted after
    simp [State.setObjState_objState_self]

private theorem countP_pos_of_witness {l : List α} {p : α → Bool}
    {a : α} (ha : a ∈ l) (hp : p a = true) :
    0 < l.countP p := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    simp only [List.countP_cons]
    cases ha with
    | head => simp [hp]
    | tail _ ha' => have := ih ha'; split <;> omega

/-- If `o < P.length` and `s.objState o = .uninitialized`, then `uninitCount > 0`. -/
private lemma uninitCount_pos (P : Program) (s : State) (o : Nat)
    (hLt : o < P.length) (hU : s.objState o = .uninitialized) :
    0 < s.uninitCount P := by
  unfold State.uninitCount
  exact countP_pos_of_witness (List.mem_range.mpr hLt) (by simp [hU])

/-! ## Mutual Totality

The three relations are simultaneously total and monotone in `uninitCount`. -/

section Totality

variable (P : Program)

/-- Combined totality + monotonicity motive for `TriggerInit`. -/
private abbrev TT (n : Nat) : Prop :=
  ∀ s o, s.uninitCount P ≤ n →
    ∃ s', TriggerInit P s o s' ∧ s'.uninitCount P ≤ s.uninitCount P

/-- Combined totality + monotonicity motive for `EvalInit`. -/
private abbrev ET (n : Nat) : Prop :=
  ∀ s accs, s.uninitCount P ≤ n →
    ∃ s' v, EvalInit P s accs s' v ∧ s'.uninitCount P ≤ s.uninitCount P

/-- Combined totality + monotonicity motive for `InitProps`. -/
private abbrev IT (n : Nat) : Prop :=
  ∀ s o ni props, s.uninitCount P ≤ n →
    ∃ s', InitProps P s o ni props s' ∧ s'.uninitCount P ≤ s.uninitCount P

/-- `EvalInit` totality follows from `TriggerInit` totality at the same level. -/
private theorem ET_of_TT {n : Nat} (hTT : TT P n) : ET P n := by
  intro s accs hBound
  induction accs generalizing s with
  | nil => exact ⟨s, .proper, EvalInit.nil s, Nat.le_refl _⟩
  | cons acc rest ih =>
    obtain ⟨ot, pt⟩ := acc
    obtain ⟨s_mid, hTrig, hMono_t⟩ := hTT s ot hBound
    obtain ⟨s_final, rv_rest, hRest, hMono_r⟩ :=
      ih s_mid (Nat.le_trans hMono_t hBound)
    exact ⟨s_final, _, EvalInit.cons s ot pt rest s_mid s_final _ rv_rest
      hTrig rfl hRest, Nat.le_trans hMono_r hMono_t⟩

/-- `InitProps` totality follows from `EvalInit` totality at the same level. -/
private theorem IT_of_ET {n : Nat} (hET : ET P n) : IT P n := by
  intro s o ni props hBound
  induction props generalizing s ni with
  | nil => exact ⟨s, InitProps.nil s o ni, Nat.le_refl _⟩
  | cons prop rem ih =>
    obtain ⟨s', v, hEval, hMono_e⟩ := hET s prop.init hBound
    have hBound' : (s'.writeProperty o ni v).uninitCount P ≤ n := by
      rw [uninitCount_writeProperty]; exact Nat.le_trans hMono_e hBound
    obtain ⟨s'', hRest, hMono_r⟩ := ih (s'.writeProperty o ni v) (ni + 1) hBound'
    exact ⟨s'', InitProps.cons s o ni prop rem s' v s'' hEval hRest,
      Nat.le_trans hMono_r (by rw [uninitCount_writeProperty]; exact hMono_e)⟩

/-- Core: `TriggerInit` totality at level `n+1`, given `InitProps` at level `n`. -/
private theorem TT_succ {n : Nat} (hIT : IT P n) : TT P (n + 1) := by
  intro s o hBound
  by_cases hU : s.objState o = .uninitialized
  · -- Object is uninitialized: must initialize
    cases hF : P[o]? with
    | none =>
      -- Unknown object: initUnknown
      refine ⟨_, TriggerInit.initUnknown s o hU hF, ?_⟩
      exact Nat.le_trans
        (uninitCount_setObjState_le P _ o .initialized (by decide))
        (uninitCount_setObjState_le P s o .initializing (by decide))
    | some obj =>
      -- Known object: initialize properties, then mark initialized
      have hLt : o < P.length := by
        rcases Nat.lt_or_ge o P.length with h | h
        · exact h
        · exact absurd hF (by rw [List.getElem?_eq_none h]; exact fun h => nomatch h)
      have hDec : (s.setObjState o .initializing).uninitCount P < s.uninitCount P :=
        uninitCount_setObjState_initializing_lt P s o hLt hU
      have hBound' : (s.setObjState o .initializing).uninitCount P ≤ n := by omega
      obtain ⟨s', hProps, hMono⟩ :=
        hIT (s.setObjState o .initializing) o 0 obj.props hBound'
      refine ⟨s'.setObjState o .initialized,
        TriggerInit.initKnown s o obj s' hU hF hProps, ?_⟩
      exact Nat.le_trans
        (uninitCount_setObjState_le P s' o .initialized (by decide))
        (Nat.le_trans hMono
          (uninitCount_setObjState_le P s o .initializing (by decide)))
  · -- Object not uninitialized: skip
    exact ⟨s, TriggerInit.skip s o hU, Nat.le_refl _⟩

/-- The three relations are simultaneously total, by induction on `uninitCount`. -/
private theorem mutual_total (n : Nat) : TT P n ∧ ET P n ∧ IT P n := by
  induction n with
  | zero =>
    have hTT : TT P 0 := by
      intro s o hBound
      by_cases hU : s.objState o = .uninitialized
      · -- o must be out of range (uninitCount = 0)
        have hGe : P.length ≤ o := by
          rcases Nat.lt_or_ge o P.length with hlt | hge
          · have := uninitCount_pos P s o hlt hU; omega
          · exact hge
        exact ⟨_, TriggerInit.initUnknown s o hU (List.getElem?_eq_none hGe),
          Nat.le_trans
            (uninitCount_setObjState_le P _ o .initialized (by decide))
            (uninitCount_setObjState_le P s o .initializing (by decide))⟩
      · exact ⟨s, TriggerInit.skip s o hU, Nat.le_refl _⟩
    exact ⟨hTT, ET_of_TT P hTT, IT_of_ET P (ET_of_TT P hTT)⟩
  | succ n ih =>
    have hTT := TT_succ P ih.2.2
    exact ⟨hTT, ET_of_TT P hTT, IT_of_ET P (ET_of_TT P hTT)⟩

end Totality

/-! ## Totality Theorems -/

/-- Every state and object admits a `TriggerInit` derivation. -/
theorem TriggerInit_total (P : Program) (s : State) (o : Nat) :
    ∃ s', TriggerInit P s o s' :=
  let ⟨s', h, _⟩ := (mutual_total P (s.uninitCount P)).1 s o (Nat.le_refl _)
  ⟨s', h⟩

/-- Every state and access list admits an `EvalInit` derivation. -/
theorem EvalInit_total (P : Program) (s : State) (accs : List PropAccess) :
    ∃ s' v, EvalInit P s accs s' v :=
  let ⟨s', v, h, _⟩ := (mutual_total P (s.uninitCount P)).2.1 s accs (Nat.le_refl _)
  ⟨s', v, h⟩

/-- Every state, object, and property list admits an `InitProps` derivation. -/
theorem InitProps_total (P : Program) (s : State) (o ni : Nat)
    (props : List PropDecl) :
    ∃ s', InitProps P s o ni props s' :=
  let ⟨s', h, _⟩ := (mutual_total P (s.uninitCount P)).2.2 s o ni props (Nat.le_refl _)
  ⟨s', h⟩

/-! ## Fuel Stability

Combining totality with the stable backward direction (big-step → interpreter)
from `InterpBig.lean`. -/

/-- The fuel-based interpreter eventually stabilizes: there exists a fuel
    level `N` such that for all `fuel ≥ N`, `triggerInit` returns the same
    result. -/
theorem triggerInit_fuel_stable (P : Program) (s : State) (o : Nat) :
    ∃ N, ∀ fuel, fuel ≥ N → triggerInit P fuel s o = triggerInit P N s o := by
  obtain ⟨s', h⟩ := TriggerInit_total P s o
  obtain ⟨N, hN⟩ := TriggerInit_determines_triggerInit_stable P s s' o h
  exact ⟨N, fun fuel hge => by rw [hN fuel hge, hN N (Nat.le_refl N)]⟩

/-- Fuel stability for `evalInit`. -/
theorem evalInit_fuel_stable (P : Program) (s : State)
    (accs : List PropAccess) :
    ∃ N, ∀ fuel, fuel ≥ N →
      evalInit P fuel s accs = evalInit P N s accs := by
  obtain ⟨s', v, h⟩ := EvalInit_total P s accs
  obtain ⟨N, hN⟩ := EvalInit_determines_evalInit_stable P s s' accs v h
  exact ⟨N, fun fuel hge => by rw [hN fuel hge, hN N (Nat.le_refl N)]⟩

/-- Fuel stability for `initProps`. -/
theorem initProps_fuel_stable (P : Program) (s : State)
    (o ni : Nat) (props : List PropDecl) :
    ∃ N, ∀ fuel, fuel ≥ N →
      initProps P fuel s o ni props = initProps P N s o ni props := by
  obtain ⟨s', h⟩ := InitProps_total P s o ni props
  obtain ⟨N, hN⟩ := InitProps_determines_initProps_stable P s s' o ni props h
  exact ⟨N, fun fuel hge => by rw [hN fuel hge, hN N (Nat.le_refl N)]⟩

end TAPL.StaticInit
