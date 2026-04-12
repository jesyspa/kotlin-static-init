# StaticInit TODO

## Remaining sorry's
- [ ] `poisonRead_cycle_witness_ind` (Trace.lean) — propagation through initPropsT with
      o uninitialized, requires tracking o's state (uninitialized→initialized transition)
      and showing poisonRead is always within a triggerInitT subcall
- [ ] `hasPoisonReadT_exists_trigger` (Analysis.lean) — decompose executeT foldl trace
- [ ] `hasPoisonRead_implies_hasPoisonReadT` (Analysis.lean) — bridge small-step → traced
- [ ] `cycle_of_witness` same-object case (Analysis.lean)
- [ ] `mayBeUninitialized_implies_cycle` main body (Analysis.lean) — depends on above
- [ ] `hb_path_qualifier_to_endInit` (PathLemmas.lean)
- [ ] `hb_path_prop_to_endInit` (PathLemmas.lean)
- [ ] `hb_path_qualifier_to_prop` (PathLemmas.lean)

## Further work
- [ ] Revisit completeness: only access-edge nodes on cycles may matter
- [ ] Formalize concurrent semantics to give mutual trigger cycles operational meaning

## Extensions
- [ ] Recursive objects
- [ ] Init blocks
- [ ] Function declarations
- [ ] Files (TopLevelNode)
- [ ] Enum entries and companion objects
- [ ] Inheritance
- [ ] Instance tracking
