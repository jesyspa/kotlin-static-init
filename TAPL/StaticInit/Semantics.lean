/-
# Static Initialization Analysis — Small-Step Operational Semantics

Models how objects are lazily initialized at runtime using a small-step
semantics with an explicit continuation stack.

Key aspects:
- Objects can be in three states: Uninitialized, Initializing, Initialized
- Accessing a property of an uninitialized object triggers its initialization
- Accessing a property of an already-initializing object returns poison
  (this is the "use before initialization" scenario)
- Within an object, properties are initialized in declaration order

The continuation stack makes the call structure explicit, which simplifies
connecting execution traces to graph structure.
-/
import TAPL.StaticInit.Defs

namespace TAPL.StaticInit

/-- Initialization state of an object. -/
inductive ObjState where
  | uninitialized
  | initializing
  | initialized
  deriving DecidableEq, Repr

/-- A value is either a proper value or a poison (zero/null) value read from
    an uninitialized property. -/
inductive Value where
  | proper
  | poison
  deriving DecidableEq, Repr

/-- Global state during program initialization. -/
structure State where
  /-- Initialization state of each object. -/
  objState : Nat → ObjState
  /-- The store: maps (object index, property index) to a value, or `none` if
      the property slot has not yet been written. -/
  store : Nat → Nat → Option Value

/-- The initial state: all objects uninitialized, all property slots empty. -/
def State.initial : State where
  objState := fun _ => .uninitialized
  store := fun _ _ => none

/-- Update the object state for a single object. -/
def State.setObjState (s : State) (o : Nat) (st : ObjState) : State :=
  { s with objState := Function.update s.objState o st }

/-- Write a value to a property slot. -/
def State.writeProperty (s : State) (o : Nat) (p : Nat) (v : Value) :
    State :=
  { s with
    store := Function.update s.store o (Function.update (s.store o) p (some v)) }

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
  /-- Evaluate the accesses in a property initializer, write the result to
      property `o[p]`, then continue with the remaining properties of `o`
      starting at `nextIdx`.
      `accesses` is the list of dependencies not yet resolved.
      `val` accumulates the result: `proper` if all reads so far are proper,
      `poison` if any read returned a poison value. -/
  | evalAndWrite (o : Nat) (p : Nat) (accesses : List PropAccess)
      (val : Value) (nextIdx : Nat) (remaining : List PropDecl)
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
  | triggerSkip (o : Nat) (st : ObjState)
  deriving DecidableEq, Repr

/-! ## Small-Step Transition Function -/

/-- Take one step. Returns `none` if the stack is empty (terminal). -/
def step (P : Program) (c : Config) : Option (Config × StepEvent) :=
  match c.stack with
  | [] => none
  | frame :: rest =>
    match frame with
    | .trigger o =>
      match c.state.objState o with
      | .uninitialized =>
        let s' := c.state.setObjState o .initializing
        match P[o]? with
        | none =>
          some (⟨s'.setObjState o .initialized, rest⟩, .beginInit o)
        | some obj =>
          some (⟨s', .initObj o 0 obj.props :: rest⟩, .beginInit o)
      | st =>
        some (⟨c.state, rest⟩, .triggerSkip o st)

    | .initObj o nextIdx props =>
      match props with
      | [] =>
        some (⟨c.state.setObjState o .initialized, rest⟩, .endInit o)
      | prop :: remaining =>
        some (⟨c.state,
               .evalAndWrite o nextIdx prop.init .proper (nextIdx + 1) remaining :: rest⟩,
              .silent)

    | .evalAndWrite o p accesses v nextIdx remaining =>
      match accesses with
      | [] =>
        let s' := c.state.writeProperty o p v
        some (⟨s', .initObj o nextIdx remaining :: rest⟩, .silent)
      | (o', p') :: restAccesses =>
        match c.state.objState o' with
        | .uninitialized =>
          some (⟨c.state,
                 .trigger o' :: .evalAndWrite o p accesses v nextIdx remaining :: rest⟩,
                .silent)
        | _ =>
          let storeVal := c.state.store o' p'
          let readVal := match storeVal with
            | some rv => rv
            | none => .poison
          let v' := match v, readVal with
            | .poison, _ => .poison
            | _, .poison => .poison
            | .proper, .proper => .proper
          let evt := match storeVal with
            | none => .poisonRead o' p'
            | some _ => .properRead o' p'
          some (⟨c.state, .evalAndWrite o p restAccesses v' nextIdx remaining :: rest⟩, evt)

/-! ## Multi-Step Execution -/

/-- Run `n` steps, collecting events. -/
def steps (P : Program) (c : Config) : Nat → Config × List StepEvent
  | 0 => (c, [])
  | n + 1 =>
    match step P c with
    | none => (c, [])
    | some (c', evt) =>
      let (c'', evts) := steps P c' n
      (c'', evt :: evts)

/-- Run until the stack is empty (or fuel runs out). -/
def run (P : Program) (fuel : Nat) (c : Config) : Config × List StepEvent :=
  steps P c fuel

/-- An initialization order is a permutation of the program's object indices. -/
structure InitOrder (P : Program) where
  order : List Nat
  isPermutation : order.Perm (List.range P.length)

/-- The initial configuration for a given init order. -/
def initConfig (ord : InitOrder P) : Config :=
  ⟨State.initial, ord.order.map .trigger⟩

/-- Execute a program with a given init order. -/
def execute (P : Program) (ord : InitOrder P) : State :=
  let fuel := P.length * (P.length + 1) * 10
  (run P fuel (initConfig ord)).1.state

/-! ## Poison Read Predicates -/

/-- Whether a poison read of `(o, p)` occurs during execution. -/
def hasPoisonRead (P : Program) (ord : InitOrder P)
    (o : Nat) (p : Nat) : Prop :=
  ∃ fuel, .poisonRead o p ∈ (run P fuel (initConfig ord)).2

/-- A property may have a poison read under some init order. -/
def mayBeUninitialized (P : Program) (o : Nat) (p : Nat) : Prop :=
  ∃ ord : InitOrder P, hasPoisonRead P ord o p

/-- A property is always initialized if no init order produces a poison read. -/
def alwaysInitialized (P : Program) (o : Nat) (p : Nat) : Prop :=
  ∀ ord : InitOrder P, ¬hasPoisonRead P ord o p

/-! ## Inductive Step Relation -/

/-- The small-step transition relation. -/
inductive Step (P : Program) : Config → StepEvent → Config → Prop where
  | triggerUninit (s : State) (o : Nat) (obj : ObjDecl) (rest : List Frame)
      (hUninit : s.objState o = .uninitialized)
      (hFind : P[o]? = some obj) :
      Step P ⟨s, .trigger o :: rest⟩ (.beginInit o)
        ⟨s.setObjState o .initializing, .initObj o 0 obj.props :: rest⟩

  | triggerUninitUnknown (s : State) (o : Nat) (rest : List Frame)
      (hUninit : s.objState o = .uninitialized)
      (hFind : P[o]? = none) :
      Step P ⟨s, .trigger o :: rest⟩ (.beginInit o)
        ⟨(s.setObjState o .initializing).setObjState o .initialized, rest⟩

  | triggerSkip (s : State) (o : Nat) (st : ObjState) (rest : List Frame)
      (hNotUninit : s.objState o = st) (hSt : st ≠ .uninitialized) :
      Step P ⟨s, .trigger o :: rest⟩ (.triggerSkip o st)
        ⟨s, rest⟩

  | initObjCons (s : State) (o : Nat) (nextIdx : Nat) (prop : PropDecl)
      (remaining : List PropDecl) (rest : List Frame) :
      Step P ⟨s, .initObj o nextIdx (prop :: remaining) :: rest⟩ .silent
        ⟨s, .evalAndWrite o nextIdx prop.init .proper (nextIdx + 1) remaining :: rest⟩

  | initObjDone (s : State) (o : Nat) (nextIdx : Nat) (rest : List Frame) :
      Step P ⟨s, .initObj o nextIdx [] :: rest⟩ (.endInit o)
        ⟨s.setObjState o .initialized, rest⟩

  | evalDone (s : State) (o : Nat) (p : Nat) (v : Value)
      (nextIdx : Nat) (remaining : List PropDecl) (rest : List Frame) :
      Step P ⟨s, .evalAndWrite o p [] v nextIdx remaining :: rest⟩ .silent
        ⟨s.writeProperty o p v, .initObj o nextIdx remaining :: rest⟩

  | evalAccessTrigger (s : State) (o : Nat) (p : Nat)
      (o' : Nat) (p' : Nat) (restAccesses : List PropAccess)
      (v : Value) (nextIdx : Nat) (remaining : List PropDecl)
      (rest : List Frame)
      (hUninit : s.objState o' = .uninitialized) :
      Step P ⟨s, .evalAndWrite o p ((o', p') :: restAccesses) v nextIdx remaining :: rest⟩
        .silent
        ⟨s, .trigger o' :: .evalAndWrite o p ((o', p') :: restAccesses) v nextIdx remaining :: rest⟩

  | evalAccessPoison (s : State) (o : Nat) (p : Nat)
      (o' : Nat) (p' : Nat) (restAccesses : List PropAccess)
      (v : Value) (nextIdx : Nat) (remaining : List PropDecl)
      (rest : List Frame)
      (hNotUninit : s.objState o' ≠ .uninitialized)
      (hStore : s.store o' p' = none) :
      Step P ⟨s, .evalAndWrite o p ((o', p') :: restAccesses) v nextIdx remaining :: rest⟩
        (.poisonRead o' p')
        ⟨s, .evalAndWrite o p restAccesses .poison nextIdx remaining :: rest⟩

  | evalAccessProper (s : State) (o : Nat) (p : Nat)
      (o' : Nat) (p' : Nat) (rv : Value) (restAccesses : List PropAccess)
      (v : Value) (nextIdx : Nat) (remaining : List PropDecl)
      (rest : List Frame)
      (hNotUninit : s.objState o' ≠ .uninitialized)
      (hStore : s.store o' p' = some rv) :
      Step P ⟨s, .evalAndWrite o p ((o', p') :: restAccesses) v nextIdx remaining :: rest⟩
        (.properRead o' p')
        ⟨s, .evalAndWrite o p restAccesses (match v, rv with
          | .poison, _ => .poison | _, .poison => .poison
          | .proper, .proper => .proper) nextIdx remaining :: rest⟩

end TAPL.StaticInit
