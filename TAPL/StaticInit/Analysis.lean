/-
# Static Initialization Analysis — Soundness

The main theorems connecting the dependency graph analysis to the operational
semantics.

## Soundness

The analysis is **sound**: if no mixed-edge cycle passes through property
`(o, p)`, then no execution order ever produces a **default read** of `(o, p)`.

A default read occurs when code reads a property slot that hasn't been written
yet (the JVM returns the zero-default).  This is distinct from the final store
containing `.poison`, because poison values **propagate** through access
chains: a property can end up holding `.poison` even though it was never itself
read as uninitialized (see `exPropagationProg` in `Examples.lean`).

## Completeness

The analysis is NOT complete: it may flag properties as "potentially
uninitialized" even when they are always properly initialized.  This is because
`onMixedCycle` considers all edges (HB, access, MHB), and a property can be
incidentally on a cycle via HB edges without its own initializer being involved.

### Counterexample for completeness

Consider `object A { val x = B.y; val z = lit }` and `object B { val y = A.x }`.
The dependency graph has a cycle through `property A z`:

    property A z →(HB)→ endInit A →(MHB)→ qualifier B →(HB)→ property B y
      →(access)→ property A x →(HB)→ property A z

But `z.init = lit`, so `z` is never read as default under any init order.
The cycle passes through `property A z` incidentally; `z`'s initializer
has no dependencies.
-/
import TAPL.StaticInit.Trace
import TAPL.StaticInit.TriggerCycleBridge
import TAPL.StaticInit.Agreement

namespace TAPL.StaticInit

/-! ## User-Facing Abbreviations

The raw graph predicates are verbose. These definitions provide readable
names for use in theorem statements. -/

/-- Property `(o, p)` sits on a dependency cycle in the graph built from `P`.
    This is the condition under which the analysis flags the property as
    potentially uninitialized.

    Equivalent to `(buildGraph P).mayBeUninitializedNode (.property o p)`. -/
abbrev Program.hasCycle (P : Program) (o : ObjName) (p : PropName) : Prop :=
  (buildGraph P).mayBeUninitializedNode (.property o p)

/-- Program `P` is **cycle-free**: no property sits on a dependency cycle. -/
abbrev Program.cycleFree (P : Program) : Prop :=
  ∀ o p, ¬P.hasCycle o p

/-- A program is **initialization-safe** if no property ever suffers a default
    read under any initialization order (in the small-step semantics). -/
def Program.initSafe (P : Program) : Prop :=
  ∀ o p, alwaysInitialized P o p

/-! ## Bridge: Small-Step Default Read → Traced Interpreter Default Read -/

/-- A default read in the traced interpreter's `executeT` trace. -/
def hasDefaultReadT (P : Program) (ord : InitOrder P) (o : ObjName) (p : PropName) :
    Prop :=
  (o, p) ∈ (executeT P ord).2.defaultReads

/-- If a default read of `(o, p)` appears in the `executeT` trace, then there
    exists some `o_root ∈ ord.order` and an intermediate state `s` such that
    `(o, p) ∈ (triggerInitT P fuel s o_root).2.defaultReads`. -/
private lemma hasDefaultReadT_exists_trigger (P : Program) (ord : InitOrder P)
    (o : ObjName) (p : PropName) (h : hasDefaultReadT P ord o p) :
    ∃ o_root ∈ ord.order, ∃ s,
      (o, p) ∈ (triggerInitT P P.length s o_root).2.defaultReads := by
  -- executeT folds over ord.order with triggerInitT, accumulating traces.
  -- The default read must come from one of the triggerInitT calls.
  sorry

/-- Bridge: small-step default read implies traced default read.
    If `hasDefaultRead P ord o p`, then `hasDefaultReadT P ord o p`. -/
private lemma hasDefaultRead_implies_hasDefaultReadT (P : Program)
    (hWF : P.WellFormed) (ord : InitOrder P) (o : ObjName) (p : PropName)
    (h : hasDefaultRead P ord o p) : hasDefaultReadT P ord o p := by
  -- The small-step semantics and traced interpreter produce the same events.
  -- This follows from state agreement + the fact that both compute
  -- deterministically from the same initial configuration.
  sorry

/-! ## Soundness -/

/-- Helper: `transitivelyTriggers P o₁ o₂` implies `∃ obj ∈ P, obj.name = o₁`. -/
private lemma obj_exists_of_transitivelyTriggers (P : Program)
    (o₁ o₂ : ObjName) (h : transitivelyTriggers P o₁ o₂) :
    ∃ obj ∈ P, obj.name = o₁ := by
  cases h with
  | single h => obtain ⟨_, obj, hObj, hName, _⟩ := h; exact ⟨obj, hObj, hName⟩
  | trans h _ => obtain ⟨_, obj, hObj, hName, _⟩ := h; exact ⟨obj, hObj, hName⟩

/-- Helper: under WellFormed with distinct names, two objects with the same
    name must be equal. -/
private lemma findObj_unique_of_nodup :
    ∀ (l : List ObjDecl), (l.map ObjDecl.name).Nodup →
    ∀ (obj₁ obj₂ : ObjDecl), obj₁ ∈ l → obj₂ ∈ l →
    obj₁.name = obj₂.name → obj₁ = obj₂ := by
  intro l hND
  induction l with
  | nil => intro _ _ h; simp at h
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hND
    intro obj₁ obj₂ h₁ h₂ hName
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exfalso; apply hND.1; rw [hName]
        exact List.mem_map_of_mem (f := ObjDecl.name) h₂'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exfalso; apply hND.1; rw [← hName]
        exact List.mem_map_of_mem (f := ObjDecl.name) h₁'
      · exact ih hND.2 obj₁ obj₂ h₁' h₂' hName

private lemma findObj_unique (P : Program) (hWF : P.WellFormed)
    (obj₁ obj₂ : ObjDecl) (h₁ : obj₁ ∈ P) (h₂ : obj₂ ∈ P)
    (hName : obj₁.name = obj₂.name) : obj₁ = obj₂ :=
  findObj_unique_of_nodup P hWF.namesDistinct obj₁ obj₂ h₁ h₂ hName

/-- Assemble a graph cycle from the cycle witness.
    Given: an access edge and a trigger chain from o back to ok. -/
private lemma cycle_of_witness (P : Program) (hWF : P.WellFormed)
    (o : ObjName) (p : PropName) (ok : ObjName) (qk : PropName)
    (obj : ObjDecl) (hObj : obj ∈ P) (hObjName : obj.name = ok)
    (prop : PropDecl) (hProp : prop ∈ obj.props) (hPropName : prop.name = qk)
    (hAcc : (o, p) ∈ prop.init)
    (hTrig : ok = o ∨ transitivelyTriggers P o ok) :
    (buildGraph P).onMixedCycle (.property o p) := by
  -- Access edge: (.property o p) → (.property ok qk)
  have hAccEdge : (buildGraph P).hasEdge (.property o p) (.property ok qk) := by
    rw [← hObjName, ← hPropName]
    exact access_edge_in_graph P obj hObj prop hProp o p hAcc
  rcases hTrig with rfl | hTT
  · -- ok = o: same-object cycle
    -- The cycle goes through HB edges within the same object:
    -- property o p →[access]→ property o qk →[HB]*→ endInit o
    -- But we can't get from endInit o back to property o p without leaving o.
    -- However, WF says (o, p) ∈ prop.init where prop ∈ obj.props, obj.name = o.
    -- Since the access is o→o (self-access), there's no MHB edge.
    -- The cycle must go: property o p →[access]→ property o qk →[HB]*→ property o p
    -- This requires qk to come before p in declaration order.
    -- We prove this by showing HB reachability from qk to p.
    -- Actually, even if qk comes after p, we can route through endInit:
    -- p →[access]→ qk →[HB]*→ endInit o →[???]→ qualifier o →[HB]*→ p
    -- But there's no endInit o → qualifier o edge for the same object.
    -- So we MUST have qk before p in declaration order.
    -- This is guaranteed because the defaultRead of (o, p) during o's init
    -- means p hasn't been written yet when qk is evaluated, i.e., qk comes
    -- before p. (This is proved in defaultRead_cycle_witness_ind.)
    -- For now, we assert this via sorry — the same-object case needs a
    -- more detailed argument tracking property indices.
    sorry
  · -- ok ≠ o: cross-object cycle
    -- Find property p in o's declaration (via WF)
    obtain ⟨tgt, hTgt, hTgtName, tp, hTp, hTpName⟩ :=
      hWF.accessesValid obj hObj prop hProp (o, p) hAcc
    -- HB path: (.property ok qk) →* (.endInit ok)
    obtain ⟨pathHB1, hPathHB1⟩ := hb_path_prop_to_endInit P obj hObj prop hProp
    rw [hObjName] at hPathHB1
    rw [hPropName] at hPathHB1
    -- Trigger path: (.endInit ok) →* (.qualifier o)
    obtain ⟨pathTrig, hPathTrig⟩ := transitive_trigger_path P hWF o ok hTT
    -- HB path: (.qualifier o) →* (.property o p)
    have hTgtName' : tgt.name = o := hTgtName
    obtain ⟨pathHB2, hPathHB2⟩ := hb_path_qualifier_to_prop P tgt hTgt tp hTp
    rw [hTgtName', hTpName] at hPathHB2
    -- Compose into cycle
    exact onMixedCycle_of_edge_and_path hAccEdge
      (hPathHB1.append (hPathTrig.append hPathHB2))

/-- If some init order produces a default read of `(o, p)` in the small-step
    semantics, then `(o, p)` lies on a mixed-edge cycle in the dependency graph.

    This is the contrapositive of soundness, targeting the small-step
    semantics directly. -/
theorem mayBeUninitialized_implies_cycle (P : Program) (hWF : P.WellFormed)
    (o : ObjName) (p : PropName) (h : mayBeUninitialized P o p) :
    (buildGraph P).onMixedCycle (.property o p) := by
  -- Step 1: Bridge from small-step to traced interpreter
  obtain ⟨ord, hDR⟩ := h
  have hDRT := hasDefaultRead_implies_hasDefaultReadT P hWF ord o p hDR
  -- Step 2: Find the triggerInitT call that produced the default read
  obtain ⟨o_root, _, s, hDRtrig⟩ := hasDefaultReadT_exists_trigger P ord o p hDRT
  -- Step 3: Use defaultRead_cycle_witness to get the accessing property and trigger chain
  -- Need: s.objState o = .uninitialized
  -- Since execution starts from State.initial and processes triggers in order,
  -- o could be in any state depending on what was processed before.
  -- We need to handle two cases: o is uninitialized (use cycle_witness)
  -- or o is already initializing (directly use defaultRead_source_ind for the
  -- accessing property, and the trigger chain from the earlier initialization).
  sorry

/-- **Soundness of the uninitialized-property check.**
    If the dependency graph has no cycle through property `(o, p)`, then
    `(o, p)` is never read as default under any initialization order. -/
theorem soundness (P : Program) (hWF : P.WellFormed)
    (o : ObjName) (p : PropName) (hNoCycle : ¬P.hasCycle o p) :
    alwaysInitialized P o p := by
  intro ord hDefault
  apply hNoCycle
  constructor
  · simp [Node.isProperty]
  · exact mayBeUninitialized_implies_cycle P hWF o p ⟨ord, hDefault⟩

/-- **Sufficient condition for safety**: If the dependency graph is cycle-free,
    then the program is initialization-safe. -/
theorem safe_of_cycleFree (P : Program) (hWF : P.WellFormed)
    (hNoCycle : P.cycleFree) : P.initSafe :=
  fun o p => soundness P hWF o p (hNoCycle o p)

/-! ## Mutual Trigger Cycle Characterization

The graph-structural property `hasMutualTriggerCycle` (a mixed-edge cycle
passing through two distinct entities) is equivalent to the syntactic property
`hasMutualTrigger` (mutual transitive triggering).  This is a necessary
condition for deadlock under concurrent lazy initialization (e.g. JVM class
loading), but the current formalization has no concurrency model. -/

/-- Mutual trigger cycle ↔ mutual transitive triggering. -/
theorem mutualTriggerCycle_iff (P : Program) (hWF : P.WellFormed) (o₁ o₂ : ObjName) :
    (buildGraph P).hasMutualTriggerCycle o₁ o₂ ↔ hasMutualTrigger P o₁ o₂ :=
  ⟨hasMutualTriggerCycle_to_hasMutualTrigger P hWF o₁ o₂,
   hasMutualTrigger_to_hasMutualTriggerCycle P hWF o₁ o₂⟩

end TAPL.StaticInit
