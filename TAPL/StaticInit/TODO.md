# StaticInit TODO

## Core (objects with val properties only)
- [x] README.md — notes from PDF
- [x] Defs.lean — source language (simplified: Expr → List PropAccess)
- [x] Semantics.lean — small-step operational semantics
- [x] Interpreter.lean — fuel-based interpreter for `native_decide`
- [x] Graph.lean — dependency graph definitions + triggering relations
- [x] Construction.lean — graph construction from programs
- [x] ExecInvariants.lean — state simp lemmas, exec_preserves, initProps_writes_all
- [x] GraphMembership.lean — access/MHB/HB edge membership lemmas
- [x] PathLemmas.lean — MixedReachable/MixedPath combinators, HB path constructions
- [x] TriggerCycleBridge.lean — cross-entity analysis, mutual trigger cycle equivalence
- [x] Analysis.lean — soundness/completeness/deadlock theorem statements
- [x] Trace.lean — traced/untraced interpreter agreement
- [x] Agreement.lean — fuel-based ↔ small-step equivalence
- [x] Examples.lean — concrete programs with `native_decide` proofs

### Recent cleanup (steps 1-2 from review)
- [x] Replaced `Expr` (lit | propAccess) with `List PropAccess` in PropDecl.init
- [x] Renamed `Value.default` → `Value.poison`
- [x] Removed `TraceEvent`; traced interpreter now uses `StepEvent`
- [x] Added `beginInit`/`endInit` events to `StepEvent`
- [x] Updated `evalAndWrite` frame to carry accumulated value and access list

### Proofs reproved after cleanup
- [x] `exec_preserves` (ExecInvariants.lean)
- [x] `exec_preserves_not_initializing` (ExecInvariants.lean)
- [x] `initProps_writes_all` (ExecInvariants.lean)
- [x] `agree_ind` (Trace.lean)
- [x] `beginInit_was_uninitialized` (Trace.lean)
- [x] `defaultRead_source_ind` (Trace.lean)
- [x] `triggerInit_reaches_steps` (Agreement.lean)
- [x] `steps_reaches_triggerInit` (Agreement.lean)

### Remaining sorry's
- [ ] `defaultRead_cycle_witness_ind` (Trace.lean) — 1 sorry: propagation through
      initPropsT/evalInitT when target object o starts uninitialized
- [ ] `hasDefaultReadT_exists_trigger` (Analysis.lean) — decompose executeT foldl trace
- [ ] `hasDefaultRead_implies_hasDefaultReadT` (Analysis.lean) — bridge small-step → traced
- [ ] `cycle_of_witness` (Analysis.lean) — same-object cycle case
- [ ] `mayBeUninitialized_implies_cycle` (Analysis.lean) — main assembly (depends on above)

## Planned cleanup (steps 3-5 from review)

### Step 3: Split Properties.lean (~800 lines → ~4 files) ✓
- [x] ExecInvariants.lean — triggerInit_initialized, exec_preserves, store simp lemmas
- [x] GraphMembership.lean — access_edge_in_graph, mhb_edge_in_graph, HB edge lemmas
- [x] PathLemmas.lean — hb_path_*, MixedReachable.trans, cycle composition
- [x] TriggerCycleBridge.lean — hasMutualTriggerCycle ↔ hasMutualTrigger
- [x] Removed duplicate `uninit_implies_cycle` (was copy of `mayBeUninitialized_implies_cycle`)

### Step 4: Restructure Agreement.lean ✓
- [x] Updated module docstring documenting full proof chain
- [x] Extracted `evalAndWrite_reaches_steps` and `initProps_reaches_steps` from `forward_mutual`
- [x] Resolved `step` question: needed for computability of `steps`/`run`

### Step 5: Revisit Analysis.lean (in progress)
- [x] Added `beginInit_source_ind` / `beginInit_triggered_by` (Trace.lean)
- [x] Added `defaultRead_cycle_witness_ind` structure (Trace.lean) — 1 sorry remains
- [x] Added `cycle_of_witness` (Analysis.lean) — cross-object case proved, same-object sorry
- [x] Added `findObj_unique` (Analysis.lean) — proved
- [x] Added convenience extractors `evalInit_not_initializing`, `initProps_not_initializing`
- [x] Made `transitivelyTriggers_append` public (TriggerCycleBridge.lean)
- [ ] Close `defaultRead_cycle_witness_ind` sorry — propagation through initPropsT with
      o uninitialized, requires tracking o's state (uninitialized→initialized transition)
      and showing defaultRead is always within a triggerInitT subcall
- [ ] Close `hasDefaultReadT_exists_trigger` (Analysis.lean) — decompose executeT foldl
- [ ] Close `hasDefaultRead_implies_hasDefaultReadT` (Analysis.lean) — small-step bridge
- [ ] Close `cycle_of_witness` same-object case (Analysis.lean)
- [ ] Close `mayBeUninitialized_implies_cycle` main body (Analysis.lean)
- [ ] Revisit completeness: only access-edge nodes on cycles may matter
- [ ] Formalize concurrent semantics to give mutual trigger cycles operational meaning

## Extensions
- [ ] Recursive objects (TODO noted by reviewer)
- [ ] Init blocks
- [ ] Function declarations
- [ ] Files (TopLevelNode)
- [ ] Enum entries and companion objects
- [ ] Inheritance
- [ ] Instance tracking
