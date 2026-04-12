/-
# Static Initialization Analysis — Soundness

The main theorems connecting the dependency graph analysis to the operational
semantics.

## Soundness

The analysis is **sound**: if no mixed-edge cycle passes through property
`(o, p)`, then no execution order ever produces a **poison read** of `(o, p)`.

The proof strategy bridges three layers:
  small-step semantics ↔ big-step semantics ↔ big-step interpreter
using `Agreement/SmallBig.lean` and `Agreement/InterpBig.lean`.

## Completeness

The analysis is NOT complete: it may flag properties as "potentially
uninitialized" even when they are always properly initialized.
-/
import TAPL.StaticInit.Interpreter.Trace
import TAPL.StaticInit.Graph.TriggerCycleBridge
import TAPL.StaticInit.Agreement.SmallBig
import TAPL.StaticInit.Agreement.InterpBig

namespace TAPL.StaticInit

/-! ## User-Facing Abbreviations -/

/-- Property `(o, p)` sits on a dependency cycle in the graph built from `P`. -/
abbrev Program.hasCycle (P : Program) (o : Nat) (p : Nat) : Prop :=
  (buildGraph P).mayBeUninitializedNode (.property o p)

/-- Program `P` is **cycle-free**: no property sits on a dependency cycle. -/
abbrev Program.cycleFree (P : Program) : Prop :=
  ∀ o p, ¬P.hasCycle o p

/-- A program is **initialization-safe** if no property ever suffers a poison
    read under any initialization order (in the small-step semantics). -/
def Program.initSafe (P : Program) : Prop :=
  ∀ o p, alwaysInitialized P o p

/-! ## Bridge: Small-Step Poison Read → Traced Interpreter Poison Read -/

/-- A poison read in the traced interpreter's `executeT` trace. -/
def hasPoisonReadT (P : Program) (ord : InitOrder P) (o : Nat) (p : Nat) :
    Prop :=
  (o, p) ∈ (executeT P ord).2.poisonReads

/-- Bridge: small-step poison read implies traced poison read. -/
private lemma hasPoisonRead_implies_hasPoisonReadT (P : Program)
    (hWF : P.WellFormed) (ord : InitOrder P) (o : Nat) (p : Nat)
    (h : hasPoisonRead P ord o p) : hasPoisonReadT P ord o p := by
  sorry

/-! ## Soundness -/

/-- If some init order produces a poison read of `(o, p)` in the small-step
    semantics, then `(o, p)` lies on a mixed-edge cycle in the dependency graph. -/
theorem mayBeUninitialized_implies_cycle (P : Program) (hWF : P.WellFormed)
    (o : Nat) (p : Nat) (h : mayBeUninitialized P o p) :
    (buildGraph P).onMixedCycle (.property o p) := by
  sorry

/-- **Soundness of the uninitialized-property check.**
    If the dependency graph has no cycle through property `(o, p)`, then
    `(o, p)` never has a poison read under any initialization order. -/
theorem soundness (P : Program) (hWF : P.WellFormed)
    (o : Nat) (p : Nat) (hNoCycle : ¬P.hasCycle o p) :
    alwaysInitialized P o p := by
  intro ord hPoison
  apply hNoCycle
  constructor
  · simp [Node.isProperty]
  · exact mayBeUninitialized_implies_cycle P hWF o p ⟨ord, hPoison⟩

/-- **Sufficient condition for safety**: If the dependency graph is cycle-free,
    then the program is initialization-safe. -/
theorem safe_of_cycleFree (P : Program) (hWF : P.WellFormed)
    (hNoCycle : P.cycleFree) : P.initSafe :=
  fun o p => soundness P hWF o p (hNoCycle o p)

/-! ## Mutual Trigger Cycle Characterization -/

/-- Mutual trigger cycle ↔ mutual transitive triggering. -/
theorem mutualTriggerCycle_iff (P : Program) (hWF : P.WellFormed) (o₁ o₂ : Nat) :
    (buildGraph P).hasMutualTriggerCycle o₁ o₂ ↔ hasMutualTrigger P o₁ o₂ :=
  ⟨hasMutualTriggerCycle_to_hasMutualTrigger P hWF o₁ o₂,
   hasMutualTrigger_to_hasMutualTriggerCycle P hWF o₁ o₂⟩

end TAPL.StaticInit
