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
  objState : ObjName → ObjState
  /-- The store: maps (object, property) to a value, or `none` if the property
      slot has not yet been written. -/
  store : ObjName → PropName → Option Value

/-- The initial state: all objects uninitialized, all property slots empty. -/
def State.initial : State where
  objState := fun _ => .uninitialized
  store := fun _ _ => none

/-- Update the object state for a single object. -/
def State.setObjState (s : State) (o : ObjName) (st : ObjState) : State :=
  { s with objState := Function.update s.objState o st }

/-- Write a value to a property slot. -/
def State.writeProperty (s : State) (o : ObjName) (p : PropName) (v : Value) :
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
  | trigger (o : ObjName)
  /-- Initialize the remaining properties of object `o`, then mark it
      as `initialized`. -/
  | initObj (o : ObjName) (remaining : List PropDecl)
  /-- Evaluate the accesses in a property initializer, write the result to
      property `o.p`, then continue with the remaining properties of `o`.
      `accesses` is the list of dependencies not yet resolved.
      `val` accumulates the result: `proper` if all reads so far are proper,
      `poison` if any read returned a poison value. -/
  | evalAndWrite (o : ObjName) (p : PropName) (accesses : List PropAccess)
      (val : Value) (remaining : List PropDecl)
  deriving DecidableEq, Repr

/-- A configuration is a state plus a continuation stack. -/
structure Config where
  state : State
  stack : List Frame

/-! ## Step Events

Labels on transitions, recording observable events (especially default reads). -/

/-- Events that label step transitions. -/
inductive StepEvent where
  /-- No observable event. -/
  | silent
  /-- Object `o` begins initialization. -/
  | beginInit (o : ObjName)
  /-- Object `o` finishes initialization. -/
  | endInit (o : ObjName)
  /-- Property `o.p` was read from an unwritten slot (use-before-init). -/
  | defaultRead (o : ObjName) (p : PropName)
  /-- Property `o.p` was read with a proper value. -/
  | properRead (o : ObjName) (p : PropName)
  /-- Object `o` was already initializing/initialized when triggered. -/
  | triggerSkip (o : ObjName) (st : ObjState)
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
        match P.findObj o with
        | none =>
          some (⟨s'.setObjState o .initialized, rest⟩, .beginInit o)
        | some obj =>
          some (⟨s', .initObj o obj.props :: rest⟩, .beginInit o)
      | st =>
        some (⟨c.state, rest⟩, .triggerSkip o st)

    | .initObj o props =>
      match props with
      | [] =>
        some (⟨c.state.setObjState o .initialized, rest⟩, .endInit o)
      | prop :: remaining =>
        some (⟨c.state,
               .evalAndWrite o prop.name prop.init .proper remaining :: rest⟩,
              .silent)

    | .evalAndWrite o p accesses v remaining =>
      match accesses with
      | [] =>
        let s' := c.state.writeProperty o p v
        some (⟨s', .initObj o remaining :: rest⟩, .silent)
      | (o', p') :: restAccesses =>
        match c.state.objState o' with
        | .uninitialized =>
          some (⟨c.state,
                 .trigger o' :: .evalAndWrite o p accesses v remaining :: rest⟩,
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
            | none => .defaultRead o' p'
            | some _ => .properRead o' p'
          some (⟨c.state, .evalAndWrite o p restAccesses v' remaining :: rest⟩, evt)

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

/-- An initialization order is a permutation of the program's object names. -/
structure InitOrder (P : Program) where
  order : List ObjName
  isPermutation : order.Perm P.objNames

/-- The initial configuration for a given init order. -/
def initConfig (ord : InitOrder P) : Config :=
  ⟨State.initial, ord.order.map .trigger⟩

/-- Execute a program with a given init order. -/
def execute (P : Program) (ord : InitOrder P) : State :=
  let fuel := P.length * (P.length + 1) * 10
  (run P fuel (initConfig ord)).1.state

/-! ## Default Read Predicates -/

/-- Whether a default read of `(o, p)` occurs during execution. -/
def hasDefaultRead (P : Program) (ord : InitOrder P)
    (o : ObjName) (p : PropName) : Prop :=
  ∃ fuel, .defaultRead o p ∈ (run P fuel (initConfig ord)).2

/-- A property may have a default read under some init order. -/
def mayBeUninitialized (P : Program) (o : ObjName) (p : PropName) : Prop :=
  ∃ ord : InitOrder P, hasDefaultRead P ord o p

/-- A property is always initialized if no init order produces a default read. -/
def alwaysInitialized (P : Program) (o : ObjName) (p : PropName) : Prop :=
  ∀ ord : InitOrder P, ¬hasDefaultRead P ord o p

/-! ## Inductive Step Relation -/

/-- The small-step transition relation. -/
inductive Step (P : Program) : Config → StepEvent → Config → Prop where
  | triggerUninit (s : State) (o : ObjName) (obj : ObjDecl) (rest : List Frame)
      (hUninit : s.objState o = .uninitialized)
      (hFind : P.findObj o = some obj) :
      Step P ⟨s, .trigger o :: rest⟩ (.beginInit o)
        ⟨s.setObjState o .initializing, .initObj o obj.props :: rest⟩

  | triggerUninitUnknown (s : State) (o : ObjName) (rest : List Frame)
      (hUninit : s.objState o = .uninitialized)
      (hFind : P.findObj o = none) :
      Step P ⟨s, .trigger o :: rest⟩ (.beginInit o)
        ⟨(s.setObjState o .initializing).setObjState o .initialized, rest⟩

  | triggerSkip (s : State) (o : ObjName) (st : ObjState) (rest : List Frame)
      (hNotUninit : s.objState o = st) (hSt : st ≠ .uninitialized) :
      Step P ⟨s, .trigger o :: rest⟩ (.triggerSkip o st)
        ⟨s, rest⟩

  | initObjCons (s : State) (o : ObjName) (prop : PropDecl)
      (remaining : List PropDecl) (rest : List Frame) :
      Step P ⟨s, .initObj o (prop :: remaining) :: rest⟩ .silent
        ⟨s, .evalAndWrite o prop.name prop.init .proper remaining :: rest⟩

  | initObjDone (s : State) (o : ObjName) (rest : List Frame) :
      Step P ⟨s, .initObj o [] :: rest⟩ (.endInit o)
        ⟨s.setObjState o .initialized, rest⟩

  | evalDone (s : State) (o : ObjName) (p : PropName) (v : Value)
      (remaining : List PropDecl) (rest : List Frame) :
      Step P ⟨s, .evalAndWrite o p [] v remaining :: rest⟩ .silent
        ⟨s.writeProperty o p v, .initObj o remaining :: rest⟩

  | evalAccessTrigger (s : State) (o : ObjName) (p : PropName)
      (o' : ObjName) (p' : PropName) (restAccesses : List PropAccess)
      (v : Value) (remaining : List PropDecl)
      (rest : List Frame)
      (hUninit : s.objState o' = .uninitialized) :
      Step P ⟨s, .evalAndWrite o p ((o', p') :: restAccesses) v remaining :: rest⟩
        .silent
        ⟨s, .trigger o' :: .evalAndWrite o p ((o', p') :: restAccesses) v remaining :: rest⟩

  | evalAccessDefault (s : State) (o : ObjName) (p : PropName)
      (o' : ObjName) (p' : PropName) (restAccesses : List PropAccess)
      (v : Value) (remaining : List PropDecl)
      (rest : List Frame)
      (hNotUninit : s.objState o' ≠ .uninitialized)
      (hStore : s.store o' p' = none) :
      Step P ⟨s, .evalAndWrite o p ((o', p') :: restAccesses) v remaining :: rest⟩
        (.defaultRead o' p')
        ⟨s, .evalAndWrite o p restAccesses .poison remaining :: rest⟩

  | evalAccessProper (s : State) (o : ObjName) (p : PropName)
      (o' : ObjName) (p' : PropName) (rv : Value) (restAccesses : List PropAccess)
      (v : Value) (remaining : List PropDecl)
      (rest : List Frame)
      (hNotUninit : s.objState o' ≠ .uninitialized)
      (hStore : s.store o' p' = some rv) :
      Step P ⟨s, .evalAndWrite o p ((o', p') :: restAccesses) v remaining :: rest⟩
        (.properRead o' p')
        ⟨s, .evalAndWrite o p restAccesses (match v, rv with
          | .poison, _ => .poison | _, .poison => .poison
          | .proper, .proper => .proper) remaining :: rest⟩

/-- Multi-step relation (reflexive-transitive closure with event list). -/
inductive MultiStep (P : Program) : Config → List StepEvent → Config → Prop where
  | refl (c : Config) : MultiStep P c [] c
  | step (c₁ c₂ c₃ : Config) (evt : StepEvent) (evts : List StepEvent)
      (h₁ : Step P c₁ evt c₂) (h₂ : MultiStep P c₂ evts c₃) :
      MultiStep P c₁ (evt :: evts) c₃

end TAPL.StaticInit
