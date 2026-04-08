/-
# Static Initialization Analysis — Examples

Concrete programs illustrating the initialization analysis, with Kotlin code
in comments showing the corresponding real-world scenario.  Each program is
paired with `native_decide` proofs about its traced execution.
-/
import TAPL.StaticInit.Interpreter

namespace TAPL.StaticInit

/-! ## Examples

### Example 1: Simple literal (no cycles)

```kotlin
object A { val x = 42 }
// Trace: [beginInit A, endInit A]
// No default reads.
```
-/

/-- A single-object program with a literal property. -/
def exLitProg : Program :=
  [{ name := "A", props := [{ name := "x", init := [] }] }]

/-- The default reads in the literal example are empty. -/
example : (executeT exLitProg ⟨["A"], by simp [exLitProg, Program.objNames]⟩).2.defaultReads =
    [] := by
  native_decide

/-!
### Example 2: Mutual dependency (cycle → default read)

```kotlin
object A { val a = B.b }
object B { val b = A.a }
// Init order [A, B]:
//   A starts, A.a triggers B
//   B starts, B.b reads A.a → A initializing, a unwritten → default!
//   defaultReads = [(A, a)]
```
-/

/-- The mutual-dependency program from Analysis.lean. -/
def exMutualProg : Program :=
  [ { name := "A", props := [{ name := "a", init := [("B", "b")] }] },
    { name := "B", props := [{ name := "b", init := [("A", "a")] }] } ]

/-- The default reads in the mutual example are exactly `[("A", "a")]`. -/
example : (executeT exMutualProg ⟨["A", "B"],
    by simp [exMutualProg, Program.objNames]⟩).2.defaultReads =
    [("A", "a")] := by
  native_decide

/-!
### Example 3: Asymmetric dependency (one default read)

```kotlin
object A { val a = B.c; val b = 1 }
object B { val c = 2; val d = A.a }
```
-/

/-- Asymmetric dependency program. -/
def exAsymProg : Program :=
  [ { name := "A", props := [{ name := "a", init := [("B", "c")] },
                              { name := "b", init := [] }] },
    { name := "B", props := [{ name := "c", init := [] },
                              { name := "d", init := [("A", "a")] }] } ]

/-- Init order [A, B]: A.a gets default (via B.d reading A.a while A initializing). -/
example : (executeT exAsymProg ⟨["A", "B"],
    by simp [exAsymProg, Program.objNames]⟩).2.defaultReads =
    [("A", "a")] := by
  native_decide

/-- Init order [B, A]: no default reads. -/
example : (executeT exAsymProg ⟨["B", "A"],
    by show ["B", "A"].Perm ["A", "B"]; exact List.Perm.swap _ _ _⟩).2.defaultReads =
    [] := by
  native_decide

/-!
### Example 4: Three-object chain (transitive cycle)

```kotlin
object A { val a = B.b }
object B { val b = C.c }
object C { val c = A.a }
```
-/

def exChainProg : Program :=
  [ { name := "A", props := [{ name := "a", init := [("B", "b")] }] },
    { name := "B", props := [{ name := "b", init := [("C", "c")] }] },
    { name := "C", props := [{ name := "c", init := [("A", "a")] }] } ]

/-- The three-object chain has a default read of A.a. -/
example : (executeT exChainProg ⟨["A", "B", "C"],
    by simp [exChainProg, Program.objNames]⟩).2.defaultReads =
    [("A", "a")] := by
  native_decide

/-!
### Example 5: No dependencies (safe program)

```kotlin
object A { val a = 1 }
object B { val b = 2 }
```
-/

def exSafeProg : Program :=
  [ { name := "A", props := [{ name := "a", init := [] }] },
    { name := "B", props := [{ name := "b", init := [] }] } ]

example : (executeT exSafeProg ⟨["A", "B"],
    by simp [exSafeProg, Program.objNames]⟩).2.defaultReads = [] := by
  native_decide

example : (executeT exSafeProg ⟨["B", "A"],
    by show ["B", "A"].Perm ["A", "B"]; exact List.Perm.swap _ _ _⟩).2.defaultReads = [] := by
  native_decide

/-!
### Example 6: Mutual references, both safe

```kotlin
object A { val a1 = 1; val a2 = B.b1 }
object B { val b1 = 2; val b2 = A.a1 }
```
-/

def exMutualSafe : Program :=
  [ { name := "A", props := [{ name := "a1", init := [] },
                              { name := "a2", init := [("B", "b1")] }] },
    { name := "B", props := [{ name := "b1", init := [] },
                              { name := "b2", init := [("A", "a1")] }] } ]

example : (executeT exMutualSafe ⟨["A", "B"],
    by simp [exMutualSafe, Program.objNames]⟩).2.defaultReads = [] := by
  native_decide

example : (executeT exMutualSafe ⟨["B", "A"],
    by show ["B", "A"].Perm ["A", "B"]; exact List.Perm.swap _ _ _⟩).2.defaultReads = [] := by
  native_decide

/-!
### Mutual unsafe

```kotlin
object A { val a1 = B.b2; val a2 = 1 }
object B { val b1 = A.a2; val b2 = 2 }
```
-/

def exMutualUnsafe : Program :=
  [ { name := "A", props := [{ name := "a1", init := [("B", "b2")] },
                              { name := "a2", init := [] }] },
    { name := "B", props := [{ name := "b1", init := [("A", "a2")] },
                              { name := "b2", init := [] }] } ]

example : (executeT exMutualUnsafe ⟨["A", "B"],
    by simp [exMutualUnsafe, Program.objNames]⟩).2.defaultReads =
    [("A", "a2")] := by
  native_decide

example : (executeT exMutualUnsafe ⟨["B", "A"],
    by show ["B", "A"].Perm ["A", "B"]; exact List.Perm.swap _ _ _⟩).2.defaultReads =
    [("B", "b2")] := by
  native_decide

/-!
### Example 7: Which property of the target you read matters

```kotlin
object A { val a = B.late }
object B { val early = 1; val mid = A.a; val late = 2 }
```
-/

def exWhichPropProg : Program :=
  [ { name := "A", props := [{ name := "a", init := [("B", "late")] }] },
    { name := "B", props := [{ name := "early", init := [] },
                              { name := "mid", init := [("A", "a")] },
                              { name := "late", init := [] }] } ]

example : (executeT exWhichPropProg ⟨["A", "B"],
    by simp [exWhichPropProg, Program.objNames]⟩).2.defaultReads =
    [("A", "a")] := by
  native_decide

example : (executeT exWhichPropProg ⟨["B", "A"],
    by show ["B", "A"].Perm ["A", "B"]; exact List.Perm.swap _ _ _⟩).2.defaultReads =
    [("B", "late")] := by
  native_decide

/-!
### Example 8: Cascade

```kotlin
object A { val a1 = B.b1; val a2 = 1 }
object B { val b1 = C.c;  val b2 = A.a2 }
object C { val c = A.a2 }
```
-/

def exCascadeProg : Program :=
  [ { name := "A", props := [{ name := "a1", init := [("B", "b1")] },
                              { name := "a2", init := [] }] },
    { name := "B", props := [{ name := "b1", init := [("C", "c")] },
                              { name := "b2", init := [("A", "a2")] }] },
    { name := "C", props := [{ name := "c", init := [("A", "a2")] }] } ]

/-- Two default reads of A.a2: once from C.c, once from B.b2. -/
example : (executeT exCascadeProg ⟨["A", "B", "C"],
    by simp [exCascadeProg, Program.objNames]⟩).2.defaultReads =
    [("A", "a2"), ("A", "a2")] := by
  native_decide

/-! ### Counterexample: default propagation

```kotlin
object A { val a = B.b }
object B { val b = C.c }
object C { val c = B.b }
```
-/

def exPropagationProg : Program :=
  [ { name := "A", props := [{ name := "a", init := [("B", "b")] }] },
    { name := "B", props := [{ name := "b", init := [("C", "c")] }] },
    { name := "C", props := [{ name := "c", init := [("B", "b")] }] } ]

/-- The only default READ is of B.b (by C.c). A.a is never directly read as none. -/
example : (executeT exPropagationProg ⟨["A", "B", "C"],
    by simp [exPropagationProg, Program.objNames]⟩).2.defaultReads =
    [("B", "b")] := by
  native_decide

/-- But the final store has `A.a = some .poison` — propagated from B.b. -/
example : (execute exPropagationProg ⟨["A", "B", "C"],
    by simp [exPropagationProg, Program.objNames]⟩).store "A" "a" = some .poison := by
  native_decide

/-! ### Small-step default read validation -/

/-- Extract default reads from a small-step event trace. -/
private def defaultReadsOf (evts : List StepEvent) : List (ObjName × PropName) :=
  evts.filterMap fun
    | .defaultRead o p => some (o, p)
    | _ => none

-- Small-step: mutual dependency has default read of A.a
example : defaultReadsOf (run exMutualProg 100 (initConfig
    (P := exMutualProg) ⟨["A", "B"],
      by simp [exMutualProg, Program.objNames]⟩)).2
    = [("A", "a")] := by native_decide

-- Small-step: safe program has no default reads (either order)
example : defaultReadsOf (run exSafeProg 100 (initConfig
    (P := exSafeProg) ⟨["A", "B"],
      by simp [exSafeProg, Program.objNames]⟩)).2
    = [] := by native_decide

example : defaultReadsOf (run exSafeProg 100 (initConfig
    (P := exSafeProg) ⟨["B", "A"],
      by decide⟩)).2
    = [] := by native_decide

-- Small-step: asymmetric — order [A,B] has default, order [B,A] doesn't
example : defaultReadsOf (run exAsymProg 100 (initConfig
    (P := exAsymProg) ⟨["A", "B"],
      by simp [exAsymProg, Program.objNames]⟩)).2
    = [("A", "a")] := by native_decide

example : defaultReadsOf (run exAsymProg 100 (initConfig
    (P := exAsymProg) ⟨["B", "A"],
      by decide⟩)).2
    = [] := by native_decide

-- Small-step: three-object chain
example : defaultReadsOf (run exChainProg 200 (initConfig
    (P := exChainProg) ⟨["A", "B", "C"],
      by simp [exChainProg, Program.objNames]⟩)).2
    = [("A", "a")] := by native_decide

-- Small-step: mutual safe (both orders safe)
example : defaultReadsOf (run exMutualSafe 100 (initConfig
    (P := exMutualSafe) ⟨["A", "B"],
      by simp [exMutualSafe, Program.objNames]⟩)).2
    = [] := by native_decide

example : defaultReadsOf (run exMutualSafe 100 (initConfig
    (P := exMutualSafe) ⟨["B", "A"],
      by decide⟩)).2
    = [] := by native_decide

-- Small-step: mutual unsafe (both orders hit a default)
example : defaultReadsOf (run exMutualUnsafe 100 (initConfig
    (P := exMutualUnsafe) ⟨["A", "B"],
      by simp [exMutualUnsafe, Program.objNames]⟩)).2
    = [("A", "a2")] := by native_decide

example : defaultReadsOf (run exMutualUnsafe 100 (initConfig
    (P := exMutualUnsafe) ⟨["B", "A"],
      by decide⟩)).2
    = [("B", "b2")] := by native_decide

-- Small-step: cascade — two default reads of A.a2
example : defaultReadsOf (run exCascadeProg 200 (initConfig
    (P := exCascadeProg) ⟨["A", "B", "C"],
      by simp [exCascadeProg, Program.objNames]⟩)).2
    = [("A", "a2"), ("A", "a2")] := by native_decide

-- Small-step: propagation — only B.b is a direct default read
example : defaultReadsOf (run exPropagationProg 200 (initConfig
    (P := exPropagationProg) ⟨["A", "B", "C"],
      by simp [exPropagationProg, Program.objNames]⟩)).2
    = [("B", "b")] := by native_decide

end TAPL.StaticInit
