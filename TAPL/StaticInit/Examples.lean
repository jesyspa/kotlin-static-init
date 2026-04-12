/-
# Static Initialization Analysis — Examples

Concrete programs illustrating the initialization analysis, with Kotlin code
in comments showing the corresponding real-world scenario.  Each program is
paired with `native_decide` proofs about its traced execution.
-/
import TAPL.StaticInit.Interpreter.Interpreter
import TAPL.StaticInit.Syntax

namespace TAPL.StaticInit

/-! ## Examples

### Example 1: Simple literal (no cycles)

```kotlin
object A { val x = 42 }
```
-/

def exLitProg : Program := prog[
  object A
    val x
]

example : (executeT exLitProg ⟨[0], by native_decide⟩).2.poisonReads =
    [] := by
  native_decide

/-!
### Example 2: Mutual dependency (cycle → poison read)

```kotlin
object A { val a = B.b }
object B { val b = A.a }
```
-/

def exMutualProg : Program := prog[
  object A
    val a := B.b
  object B
    val b := A.a
]

example : (executeT exMutualProg ⟨[0, 1],
    by native_decide⟩).2.poisonReads =
    [(0, 0)] := by
  native_decide

/-!
### Example 3: Asymmetric dependency (one poison read)

```kotlin
object A { val a = B.c; val b = 1 }
object B { val c = 2; val d = A.a }
```
-/

def exAsymProg : Program := prog[
  object A
    val a := B.c
    val b
  object B
    val c
    val d := A.a
]

example : (executeT exAsymProg ⟨[0, 1],
    by native_decide⟩).2.poisonReads =
    [(0, 0)] := by
  native_decide

example : (executeT exAsymProg ⟨[1, 0],
    by native_decide⟩).2.poisonReads =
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

def exChainProg : Program := prog[
  object A  val a := B.b
  object B  val b := C.c
  object C  val c := A.a
]

example : (executeT exChainProg ⟨[0, 1, 2],
    by native_decide⟩).2.poisonReads =
    [(0, 0)] := by
  native_decide

/-!
### Example 5: No dependencies (safe program)

```kotlin
object A { val a = 1 }
object B { val b = 2 }
```
-/

def exSafeProg : Program := prog[
  object A  val a
  object B  val b
]

example : (executeT exSafeProg ⟨[0, 1],
    by native_decide⟩).2.poisonReads = [] := by
  native_decide

example : (executeT exSafeProg ⟨[1, 0],
    by native_decide⟩).2.poisonReads = [] := by
  native_decide

/-!
### Example 6: Mutual references, both safe

```kotlin
object A { val a1 = 1; val a2 = B.b1 }
object B { val b1 = 2; val b2 = A.a1 }
```
-/

def exMutualSafe : Program := prog[
  object A
    val a1
    val a2 := B.b1
  object B
    val b1
    val b2 := A.a1
]

example : (executeT exMutualSafe ⟨[0, 1],
    by native_decide⟩).2.poisonReads = [] := by
  native_decide

example : (executeT exMutualSafe ⟨[1, 0],
    by native_decide⟩).2.poisonReads = [] := by
  native_decide

/-!
### Mutual unsafe

```kotlin
object A { val a1 = B.b2; val a2 = 1 }
object B { val b1 = A.a2; val b2 = 2 }
```
-/

def exMutualUnsafe : Program := prog[
  object A
    val a1 := B.b2
    val a2
  object B
    val b1 := A.a2
    val b2
]

example : (executeT exMutualUnsafe ⟨[0, 1],
    by native_decide⟩).2.poisonReads =
    [(0, 1)] := by
  native_decide

example : (executeT exMutualUnsafe ⟨[1, 0],
    by native_decide⟩).2.poisonReads =
    [(1, 1)] := by
  native_decide

/-!
### Example 7: Which property of the target you read matters

```kotlin
object A { val a = B.late }
object B { val early = 1; val mid = A.a; val late = 2 }
```
-/

def exWhichPropProg : Program := prog[
  object A
    val a := B.late
  object B
    val early
    val mid := A.a
    val late
]

example : (executeT exWhichPropProg ⟨[0, 1],
    by native_decide⟩).2.poisonReads =
    [(0, 0)] := by
  native_decide

example : (executeT exWhichPropProg ⟨[1, 0],
    by native_decide⟩).2.poisonReads =
    [(1, 2)] := by
  native_decide

/-!
### Example 8: Cascade

```kotlin
object A { val a1 = B.b1; val a2 = 1 }
object B { val b1 = C.c;  val b2 = A.a2 }
object C { val c = A.a2 }
```
-/

def exCascadeProg : Program := prog[
  object A
    val a1 := B.b1
    val a2
  object B
    val b1 := C.c
    val b2 := A.a2
  object C
    val c := A.a2
]

example : (executeT exCascadeProg ⟨[0, 1, 2],
    by native_decide⟩).2.poisonReads =
    [(0, 1), (0, 1)] := by
  native_decide

/-! ### Counterexample: poison propagation

```kotlin
object A { val a = B.b }
object B { val b = C.c }
object C { val c = B.b }
```
-/

def exPropagationProg : Program := prog[
  object A  val a := B.b
  object B  val b := C.c
  object C  val c := B.b
]

example : (executeT exPropagationProg ⟨[0, 1, 2],
    by native_decide⟩).2.poisonReads =
    [(1, 0)] := by
  native_decide

example : (executeT exPropagationProg ⟨[0, 1, 2],
    by native_decide⟩).1.store 0 0 = some .poison := by
  native_decide

/-! ### Poison read validation -/

-- Mutual dependency has poison read of (0, 0)
example : (executeT exMutualProg ⟨[0, 1],
    by native_decide⟩).2.poisonReads
    = [(0, 0)] := by native_decide

-- Safe program has no poison reads (either order)
example : (executeT exSafeProg ⟨[0, 1],
    by native_decide⟩).2.poisonReads
    = [] := by native_decide

example : (executeT exSafeProg ⟨[1, 0],
    by native_decide⟩).2.poisonReads
    = [] := by native_decide

-- Asymmetric — order [0,1] has poison read, order [1,0] doesn't
example : (executeT exAsymProg ⟨[0, 1],
    by native_decide⟩).2.poisonReads
    = [(0, 0)] := by native_decide

example : (executeT exAsymProg ⟨[1, 0],
    by native_decide⟩).2.poisonReads
    = [] := by native_decide

-- Three-object chain
example : (executeT exChainProg ⟨[0, 1, 2],
    by native_decide⟩).2.poisonReads
    = [(0, 0)] := by native_decide

-- Mutual safe (both orders safe)
example : (executeT exMutualSafe ⟨[0, 1],
    by native_decide⟩).2.poisonReads
    = [] := by native_decide

example : (executeT exMutualSafe ⟨[1, 0],
    by native_decide⟩).2.poisonReads
    = [] := by native_decide

-- Mutual unsafe (both orders hit a poison read)
example : (executeT exMutualUnsafe ⟨[0, 1],
    by native_decide⟩).2.poisonReads
    = [(0, 1)] := by native_decide

example : (executeT exMutualUnsafe ⟨[1, 0],
    by native_decide⟩).2.poisonReads
    = [(1, 1)] := by native_decide

-- Cascade — two poison reads of (0, 1)
example : (executeT exCascadeProg ⟨[0, 1, 2],
    by native_decide⟩).2.poisonReads
    = [(0, 1), (0, 1)] := by native_decide

-- Propagation — only (1, 0) is a direct poison read
example : (executeT exPropagationProg ⟨[0, 1, 2],
    by native_decide⟩).2.poisonReads
    = [(1, 0)] := by native_decide

end TAPL.StaticInit
