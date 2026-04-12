/-
# Static Initialization Analysis — Small-Step Operational Semantics

Models how objects are lazily initialized at runtime using a small-step
semantics with an explicit continuation stack.

Key aspects:
- Objects track initialization progress: uninitialized, initializing
  (with a count of properties completed), or initialized
- Accessing a property of an uninitialized object triggers its initialization
- Reading a property that hasn't been written yet produces a poison read
- Within an object, properties are initialized in declaration order

The continuation stack makes the call structure explicit, which simplifies
connecting execution traces to graph structure.

See `Semantics/BigStep.lean` for the equivalent big-step inductive semantics.
-/
import TAPL.StaticInit.Defs

namespace TAPL.StaticInit

/-- Initialization progress of an object.
    Objects start uninitialized, transition to initializing (tracking how many
    properties have been written), and finally become initialized. -/
inductive ObjInitState where
  | uninitialized
  | initializing (propsCompleted : Nat)
  | initialized
  deriving DecidableEq, Repr

/-- Global state during program initialization.
    Tracks only the initialization progress of each object — we do not track
    property values since the analysis only needs to identify reads of
    not-yet-written properties. -/
structure State where
  /-- Initialization state of each object. -/
  initState : Nat → ObjInitState

/-- The initial state: all objects uninitialized. -/
def State.initial : State where
  initState := fun _ => .uninitialized

/-- Begin initializing an object (set to initializing with 0 properties done). -/
def State.beginInit (s : State) (o : Nat) : State :=
  { s with initState := Function.update s.initState o (.initializing 0) }

/-- Advance initialization progress: mark property `p` as written.
    Sets `propsCompleted` to `p + 1`. -/
def State.advanceInit (s : State) (o : Nat) (p : Nat) : State :=
  { s with initState := Function.update s.initState o (.initializing (p + 1)) }

/-- Mark an object as fully initialized. -/
def State.finishInit (s : State) (o : Nat) : State :=
  { s with initState := Function.update s.initState o .initialized }

/-- Whether property `p` of object `o` has been written.
    A property is written if the object is initialized, or is initializing
    with `propsCompleted > p`. -/
def State.propertyWritten (s : State) (o : Nat) (p : Nat) : Prop :=
  match s.initState o with
  | .initializing k => p < k
  | .initialized => True
  | .uninitialized => False

instance : Decidable (State.propertyWritten s o p) := by
  simp only [State.propertyWritten]
  cases s.initState o with
  | uninitialized => exact .isFalse not_false
  | initializing k => exact Nat.decLt p k
  | initialized => exact .isTrue trivial

/-! ## Continuation Stack

The stack represents pending work during initialization. Each frame
describes a piece of work that will resume when the current sub-task
completes. -/

/-- A continuation frame on the initialization stack. -/
inductive Frame where
  /-- Trigger initialization of object `o`. If `o` is uninitialized, this
      transitions to initObj; otherwise it's a no-op (skip). -/
  | trigger (o : Nat)
  /-- Initialize the remaining properties of object `o`, starting at property
      index `nextIdx`, then mark it as `initialized`. -/
  | initObj (o : Nat) (nextIdx : Nat) (remaining : List PropDecl)
  /-- Evaluate the accesses in a property initializer for property `o[propIdx]`,
      then advance the init progress and continue with the remaining properties
      of `o` starting at `nextIdx`.
      `accesses` is the list of dependencies not yet resolved. -/
  | eval (o : Nat) (propIdx : Nat) (accesses : List PropAccess)
      (nextIdx : Nat) (remaining : List PropDecl)
  deriving DecidableEq, Repr

/-- A configuration is a state plus a continuation stack. -/
structure Config where
  state : State
  stack : List Frame

/-! ## Step Events

Labels on transitions, recording observable events (especially poison reads). -/

/-- Events that label step transitions. -/
inductive StepEvent where
  /-- No observable event. -/
  | silent
  /-- Object `o` begins initialization. -/
  | beginInit (o : Nat)
  /-- Object `o` finishes initialization. -/
  | endInit (o : Nat)
  /-- Property `o[p]` was read from an unwritten slot (use-before-init). -/
  | poisonRead (o : Nat) (p : Nat)
  /-- Property `o[p]` was read with a proper value. -/
  | properRead (o : Nat) (p : Nat)
  /-- Object `o` was already initializing/initialized when triggered. -/
  | triggerSkip (o : Nat)
  deriving DecidableEq, Repr

/-- An initialization order is a permutation of the program's object indices. -/
structure InitOrder (P : Program) where
  order : List Nat
  isPermutation : order.Perm (List.range P.length)

/-- The initial configuration for a given init order. -/
def initConfig (ord : InitOrder P) : Config :=
  ⟨State.initial, ord.order.map .trigger⟩

/-! ## Inductive Step Relation -/

/-- The small-step transition relation. -/
inductive Step (P : Program) : Config → StepEvent → Config → Prop where
  | triggerUninit (s : State) (o : Nat) (obj : ObjDecl) (rest : List Frame)
      (hUninit : s.initState o = .uninitialized)
      (hFind : P[o]? = some obj) :
      Step P ⟨s, .trigger o :: rest⟩ (.beginInit o)
        ⟨s.beginInit o, .initObj o 0 obj.props :: rest⟩

  | triggerUninitUnknown (s : State) (o : Nat) (rest : List Frame)
      (hUninit : s.initState o = .uninitialized)
      (hFind : P[o]? = none) :
      Step P ⟨s, .trigger o :: rest⟩ (.beginInit o)
        ⟨(s.beginInit o).finishInit o, rest⟩

  | triggerSkip (s : State) (o : Nat) (rest : List Frame)
      (hNotUninit : s.initState o ≠ .uninitialized) :
      Step P ⟨s, .trigger o :: rest⟩ (.triggerSkip o)
        ⟨s, rest⟩

  | initObjCons (s : State) (o : Nat) (nextIdx : Nat) (prop : PropDecl)
      (remaining : List PropDecl) (rest : List Frame) :
      Step P ⟨s, .initObj o nextIdx (prop :: remaining) :: rest⟩ .silent
        ⟨s, .eval o nextIdx prop.init (nextIdx + 1) remaining :: rest⟩

  | initObjDone (s : State) (o : Nat) (nextIdx : Nat) (rest : List Frame) :
      Step P ⟨s, .initObj o nextIdx [] :: rest⟩ (.endInit o)
        ⟨s.finishInit o, rest⟩

  | evalDone (s : State) (o : Nat) (propIdx : Nat)
      (nextIdx : Nat) (remaining : List PropDecl) (rest : List Frame) :
      Step P ⟨s, .eval o propIdx [] nextIdx remaining :: rest⟩ .silent
        ⟨s.advanceInit o propIdx, .initObj o nextIdx remaining :: rest⟩

  | evalAccessTrigger (s : State) (o : Nat) (propIdx : Nat)
      (o' : Nat) (p' : Nat) (restAccesses : List PropAccess)
      (nextIdx : Nat) (remaining : List PropDecl)
      (rest : List Frame)
      (hUninit : s.initState o' = .uninitialized) :
      Step P ⟨s, .eval o propIdx ((o', p') :: restAccesses) nextIdx remaining :: rest⟩
        .silent
        ⟨s, .trigger o' :: .eval o propIdx ((o', p') :: restAccesses) nextIdx remaining :: rest⟩

  | evalAccessPoison (s : State) (o : Nat) (propIdx : Nat)
      (o' : Nat) (p' : Nat) (restAccesses : List PropAccess)
      (nextIdx : Nat) (remaining : List PropDecl)
      (rest : List Frame)
      (hNotUninit : s.initState o' ≠ .uninitialized)
      (hNotWritten : ¬ s.propertyWritten o' p') :
      Step P ⟨s, .eval o propIdx ((o', p') :: restAccesses) nextIdx remaining :: rest⟩
        (.poisonRead o' p')
        ⟨s, .eval o propIdx restAccesses nextIdx remaining :: rest⟩

  | evalAccessProper (s : State) (o : Nat) (propIdx : Nat)
      (o' : Nat) (p' : Nat) (restAccesses : List PropAccess)
      (nextIdx : Nat) (remaining : List PropDecl)
      (rest : List Frame)
      (hNotUninit : s.initState o' ≠ .uninitialized)
      (hWritten : s.propertyWritten o' p') :
      Step P ⟨s, .eval o propIdx ((o', p') :: restAccesses) nextIdx remaining :: rest⟩
        (.properRead o' p')
        ⟨s, .eval o propIdx restAccesses nextIdx remaining :: rest⟩

/-! ## Multi-Step Relation -/

/-- The reflexive-transitive closure of `Step`. -/
inductive Steps (P : Program) : Config → Config → Prop where
  | refl (c : Config) : Steps P c c
  | step (c c' c'' : Config) (evt : StepEvent)
      (hStep : Step P c evt c') (hRest : Steps P c' c'') :
      Steps P c c''

/-- A step event is reachable from a configuration if some sequence of
    steps passes through a transition labelled with that event. -/
def Reachable (P : Program) (c : Config) (evt : StepEvent) : Prop :=
  ∃ c' c'', Steps P c c' ∧ Step P c' evt c''

/-! ## Poison Read Predicates -/

/-- Whether a poison read of `(o, p)` occurs during execution. -/
def hasPoisonRead (P : Program) (ord : InitOrder P)
    (o : Nat) (p : Nat) : Prop :=
  Reachable P (initConfig ord) (.poisonRead o p)

/-- A property may have a poison read under some init order. -/
def mayBeUninitialized (P : Program) (o : Nat) (p : Nat) : Prop :=
  ∃ ord : InitOrder P, hasPoisonRead P ord o p

/-- A property is always initialized if no init order produces a poison read. -/
def alwaysInitialized (P : Program) (o : Nat) (p : Nat) : Prop :=
  ∀ ord : InitOrder P, ¬hasPoisonRead P ord o p

end TAPL.StaticInit
