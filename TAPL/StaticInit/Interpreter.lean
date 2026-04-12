/-
# Static Initialization Analysis — Fuel-Based Interpreter

A computable fuel-based interpreter for concrete program execution and
`native_decide` proofs in examples. This is **not** used in any theorem
proofs — those use the small-step semantics in `Semantics.lean`.

The two semantics are intentionally kept separate: the small-step semantics
is the source of truth for the analysis theorems, while this interpreter
exists purely for executable examples.
-/
import TAPL.StaticInit.Semantics

namespace TAPL.StaticInit

/-! ## Fuel-Based Interpreter

Mutually recursive evaluation functions with a fuel parameter for
termination. These mirror the small-step semantics but are structured
as a big-step interpreter for efficient computation. -/

mutual
  /-- Evaluate a property initializer (list of accesses). Returns updated
      state and value (`proper` if all reads were proper, `poison` if any
      read returned poison). -/
  def evalInit (P : Program) (fuel : Nat) (s : State)
      (accesses : List PropAccess) : State × Value :=
    match accesses with
    | [] => (s, .proper)
    | (o, p) :: rest =>
      let s' := triggerInit P fuel s o
      let readVal := match s'.store o p with
        | some v => v
        | none => .poison
      let (s'', restVal) := evalInit P fuel s' rest
      let v := match readVal, restVal with
        | .poison, _ => .poison
        | _, .poison => .poison
        | .proper, .proper => .proper
      (s'', v)

  /-- Trigger initialization of object `o` if it hasn't started yet. -/
  def triggerInit (P : Program) (fuel : Nat) (s : State) (o : Nat) :
      State :=
    match fuel with
    | 0 => s
    | fuel + 1 =>
      match s.objState o with
      | .uninitialized =>
        let s := s.setObjState o .initializing
        let s := match P[o]? with
          | none => s
          | some obj => initProps P fuel s o 0 obj.props
        s.setObjState o .initialized
      | .initializing => s
      | .initialized => s

  /-- Initialize a list of properties of object `o` in order, starting
      at property index `nextIdx`. -/
  def initProps (P : Program) (fuel : Nat) (s : State) (o : Nat)
      (nextIdx : Nat) : List PropDecl → State
    | [] => s
    | prop :: rest =>
      let (s', v) := evalInit P fuel s prop.init
      let s' := s'.writeProperty o nextIdx v
      initProps P fuel s' o (nextIdx + 1) rest
end

/-! ## Traced Interpreter

Instrumented versions that record a trace of `StepEvent`s matching the
small-step semantics. -/

/-- An execution trace is a list of step events. -/
abbrev Trace := List StepEvent

/-- Poison reads in a trace: pairs `(o, p)` where `o[p]` was read from
    an unwritten slot. -/
def Trace.poisonReads (tr : Trace) : List (Nat × Nat) :=
  tr.filterMap fun
    | .poisonRead o p => some (o, p)
    | _ => none

mutual
  /-- Instrumented `evalInit`: returns `(state, value, trace)`. -/
  def evalInitT (P : Program) (fuel : Nat) (s : State)
      (accesses : List PropAccess) : State × Value × Trace :=
    match accesses with
    | [] => (s, .proper, [])
    | (o, p) :: rest =>
      let (s', tr₁) := triggerInitT P fuel s o
      let storeVal := s'.store o p
      let readVal := match storeVal with
        | some v => v
        | none => .poison
      let evt := match storeVal with
        | none => StepEvent.poisonRead o p
        | some _ => StepEvent.properRead o p
      let (s'', restVal, tr₂) := evalInitT P fuel s' rest
      let v := match readVal, restVal with
        | .poison, _ => .poison
        | _, .poison => .poison
        | .proper, .proper => .proper
      (s'', v, tr₁ ++ [evt] ++ tr₂)

  /-- Instrumented `triggerInit`: returns `(state, trace)`. -/
  def triggerInitT (P : Program) (fuel : Nat) (s : State) (o : Nat) :
      State × Trace :=
    match fuel with
    | 0 => (s, [])
    | fuel + 1 =>
      match s.objState o with
      | .uninitialized =>
        let s := s.setObjState o .initializing
        let (s, initTrace) := match P[o]? with
          | none => (s, [])
          | some obj => initPropsT P fuel s o 0 obj.props
        (s.setObjState o .initialized,
         [.beginInit o] ++ initTrace ++ [.endInit o])
      | st => (s, [.triggerSkip o st])

  /-- Instrumented `initProps`: returns `(state, trace)`. -/
  def initPropsT (P : Program) (fuel : Nat) (s : State) (o : Nat)
      (nextIdx : Nat) : List PropDecl → State × Trace
    | [] => (s, [])
    | prop :: rest =>
      let (s', v, evalTr) := evalInitT P fuel s prop.init
      let s' := s'.writeProperty o nextIdx v
      let (s'', restTr) := initPropsT P fuel s' o (nextIdx + 1) rest
      (s'', evalTr ++ restTr)
end

/-- Execute a program with tracing using the fuel-based interpreter. -/
def executeT (P : Program) (ord : InitOrder P) : State × Trace :=
  let fuel := P.length
  ord.order.foldl
    (fun (acc : State × Trace) o =>
      let (s', tr) := triggerInitT P fuel acc.1 o
      (s', acc.2 ++ tr))
    (State.initial, [])

end TAPL.StaticInit
