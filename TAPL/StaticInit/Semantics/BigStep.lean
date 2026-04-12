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
        (hNotUninit : s.initState o ≠ .uninitialized) :
        TriggerInit P s o s
    /-- Object is uninitialized and found in the program — initialize its
        properties, then mark it as initialized. -/
    | initKnown (s : State) (o : Nat) (obj : ObjDecl) (s' : State)
        (hUninit : s.initState o = .uninitialized)
        (hFind : P[o]? = some obj)
        (hProps : InitProps P (s.beginInit o) o 0 obj.props s') :
        TriggerInit P s o (s'.finishInit o)
    /-- Object is uninitialized but not in the program — mark as initialized
        immediately. -/
    | initUnknown (s : State) (o : Nat)
        (hUninit : s.initState o = .uninitialized)
        (hFind : P[o]? = none) :
        TriggerInit P s o
          ((s.beginInit o).finishInit o)

  /-- Big-step: initializing properties of object `o` starting at index
      `nextIdx`. -/
  inductive InitProps (P : Program) :
      State → Nat → Nat → List PropDecl → State → Prop where
    /-- No remaining properties — state unchanged. -/
    | nil (s : State) (o : Nat) (nextIdx : Nat) :
        InitProps P s o nextIdx [] s
    /-- Evaluate the next property's initializer, advance the init progress,
        then continue with the remaining properties. -/
    | cons (s : State) (o : Nat) (nextIdx : Nat)
        (prop : PropDecl) (remaining : List PropDecl)
        (s' : State) (s'' : State)
        (hEval : EvalInit P s prop.init s')
        (hRest : InitProps P (s'.advanceInit o nextIdx) o
          (nextIdx + 1) remaining s'') :
        InitProps P s o nextIdx (prop :: remaining) s''

  /-- Big-step: evaluating a property initializer (list of accesses).
      For each access, trigger the target object, then continue.
      Returns the final state. (No value tracking — poison detection
      is done by checking init progress at read time.) -/
  inductive EvalInit (P : Program) :
      State → List PropAccess → State → Prop where
    /-- No accesses — state unchanged. -/
    | nil (s : State) :
        EvalInit P s [] s
    /-- Process one access: trigger the target object, then evaluate
        the remaining accesses. -/
    | cons (s : State) (o : Nat) (p : Nat) (rest : List PropAccess)
        (s' s'' : State)
        (hTrigger : TriggerInit P s o s')
        (hRest : EvalInit P s' rest s'') :
        EvalInit P s ((o, p) :: rest) s''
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
