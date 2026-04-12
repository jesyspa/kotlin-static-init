/-
# Static Initialization Analysis — Big-Step Inductive Semantics

Inductive big-step semantics for object initialization. These mirror the
structure of the fuel-based interpreter in `Interpreter/Interpreter.lean` but are
defined as inductive propositions, suitable for equational reasoning and
structural induction.

The bridge to the small-step semantics is in `Agreement/SmallBig.lean`;
the bridge to the fuel-based interpreter is in `Agreement/InterpBig.lean`.
-/
import TAPL.StaticInit.Semantics.SmallStep

namespace TAPL.StaticInit

mutual
  /-- Big-step: triggering initialization of object `o` in state `s`
      yields state `s'`. -/
  inductive TriggerInit (P : Program) : State → Nat → State → Prop where
    /-- Object is already initializing or initialized — no-op. -/
    | skip (s : State) (o : Nat)
        (hNotUninit : s.objState o ≠ .uninitialized) :
        TriggerInit P s o s
    /-- Object is uninitialized and found in the program — initialize its
        properties, then mark it as initialized. -/
    | initKnown (s : State) (o : Nat) (obj : ObjDecl) (s' : State)
        (hUninit : s.objState o = .uninitialized)
        (hFind : P[o]? = some obj)
        (hProps : InitProps P (s.setObjState o .initializing) o 0 obj.props s') :
        TriggerInit P s o (s'.setObjState o .initialized)
    /-- Object is uninitialized but not in the program — mark as initialized
        immediately. -/
    | initUnknown (s : State) (o : Nat)
        (hUninit : s.objState o = .uninitialized)
        (hFind : P[o]? = none) :
        TriggerInit P s o
          ((s.setObjState o .initializing).setObjState o .initialized)

  /-- Big-step: initializing properties of object `o` starting at index
      `nextIdx`. -/
  inductive InitProps (P : Program) :
      State → Nat → Nat → List PropDecl → State → Prop where
    /-- No remaining properties — state unchanged. -/
    | nil (s : State) (o : Nat) (nextIdx : Nat) :
        InitProps P s o nextIdx [] s
    /-- Evaluate the next property's initializer, write the result,
        then continue with the remaining properties. -/
    | cons (s : State) (o : Nat) (nextIdx : Nat)
        (prop : PropDecl) (remaining : List PropDecl)
        (s' : State) (v : Value) (s'' : State)
        (hEval : EvalInit P s prop.init s' v)
        (hRest : InitProps P (s'.writeProperty o nextIdx v) o
          (nextIdx + 1) remaining s'') :
        InitProps P s o nextIdx (prop :: remaining) s''

  /-- Big-step: evaluating a property initializer (list of accesses).
      Returns the final state and a value (`proper` if all reads were
      proper, `poison` if any read returned poison). -/
  inductive EvalInit (P : Program) :
      State → List PropAccess → State → Value → Prop where
    /-- No accesses — value is proper, state unchanged. -/
    | nil (s : State) :
        EvalInit P s [] s .proper
    /-- Process one access: trigger the target object, read the property,
        then evaluate the remaining accesses and combine values. -/
    | cons (s : State) (o : Nat) (p : Nat) (rest : List PropAccess)
        (s' s'' : State) (readVal restVal : Value)
        (hTrigger : TriggerInit P s o s')
        (hRead : readVal = match s'.store o p with
          | some v => v | none => .poison)
        (hRest : EvalInit P s' rest s'' restVal) :
        EvalInit P s ((o, p) :: rest) s'' (readVal.combine restVal)
end

/-- Big-step: executing a sequence of trigger operations (an init order). -/
inductive ExecuteOrder (P : Program) : State → List Nat → State → Prop where
  | nil (s : State) :
      ExecuteOrder P s [] s
  | cons (s s' s'' : State) (o : Nat) (rest : List Nat)
      (hTrigger : TriggerInit P s o s')
      (hRest : ExecuteOrder P s' rest s'') :
      ExecuteOrder P s (o :: rest) s''

end TAPL.StaticInit
