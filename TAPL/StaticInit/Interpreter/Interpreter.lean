/-
# Static Initialization Analysis — Fuel-Based Interpreter

A computable fuel-based interpreter for concrete program execution and
`native_decide` proofs in examples. The traced variants (`evalInitT`,
`triggerInitT`, `initPropsT`) are the single implementation; the untraced
wrappers (`evalInit`, `triggerInit`, `initProps`) project out the trace.

The interpreter mirrors the big-step inductive semantics in
`Semantics/BigStep.lean`; agreement between them is proved in
`Agreement/InterpBig.lean`.
-/
import TAPL.StaticInit.Semantics.SmallStep

namespace TAPL.StaticInit

/-! ## Traced Fuel-Based Interpreter

Mutually recursive evaluation functions with a fuel parameter for
termination and a trace of `StepEvent`s. These mirror the big-step
inductive semantics in `Semantics/BigStep.lean` but are computable for
efficient execution. -/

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
      (s'', readVal.combine restVal, tr₁ ++ [evt] ++ tr₂)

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

/-! ## Untraced Wrappers

Convenience definitions that drop the trace, preserving the untraced API. -/

/-- Evaluate a property initializer, returning only state and value. -/
def evalInit (P : Program) (fuel : Nat) (s : State)
    (accesses : List PropAccess) : State × Value :=
  let (s', v, _) := evalInitT P fuel s accesses
  (s', v)

/-- Trigger initialization of object `o`, returning only the final state. -/
def triggerInit (P : Program) (fuel : Nat) (s : State) (o : Nat) :
    State :=
  (triggerInitT P fuel s o).1

/-- Initialize properties, returning only the final state. -/
def initProps (P : Program) (fuel : Nat) (s : State) (o : Nat)
    (nextIdx : Nat) (props : List PropDecl) : State :=
  (initPropsT P fuel s o nextIdx props).1

/-- Execute a program with tracing using the fuel-based interpreter. -/
def executeT (P : Program) (ord : InitOrder P) : State × Trace :=
  let fuel := P.length
  ord.order.foldl
    (fun (acc : State × Trace) o =>
      let (s', tr) := triggerInitT P fuel acc.1 o
      (s', acc.2 ++ tr))
    (State.initial, [])

/-- Poison reads when executing `P` in the given order. The permutation
    proof is discharged automatically by `native_decide`. -/
def Program.poisonReadsFor (P : Program) (order : List Nat)
    (h : order.Perm (List.range P.length) := by native_decide) :
    List (Nat × Nat) :=
  (executeT P ⟨order, h⟩).2.poisonReads

/-- Final state when executing `P` in the given order. -/
def Program.stateFor (P : Program) (order : List Nat)
    (h : order.Perm (List.range P.length) := by native_decide) :
    State :=
  (executeT P ⟨order, h⟩).1

end TAPL.StaticInit
