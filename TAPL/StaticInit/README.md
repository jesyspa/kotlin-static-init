# Static Initialization Analysis

Formalization of "Use-before-static-initialization Analysis" — a static analysis
for determining whether static properties in Kotlin/JVM-like languages can become
uninitialized due to cyclic dependencies between enclosing entities (objects,
companion objects, enum entries, files).

## Source

PDF: `static-init.pdf` — internal design document for a Kotlin compiler checker.

## Scope of Formalization

We formalize a simplified core of the analysis:
- **Source language**: A collection of singleton objects, each containing `val`
  properties whose initializers may reference properties of other objects.
- **Operational semantics**: Objects are initialized lazily in some order;
  within each object, properties are initialized in declaration order;
  accessing an object triggers its initialization if not yet started.
- **Dependency graph**: Nodes for object qualifiers, properties, and end-of-init
  markers; edges for access (data flow), happens-before (guaranteed ordering),
  and may-happen-before (possible ordering due to lazy init).
- **Analysis**: Cycle detection on the graph characterizes which properties may
  be read before initialization.

## Main Definitions

### Source Language (`Defs.lean`)
- `PropAccess`: A reference to another object's property (`ObjName × PropName`)
- `PropDecl`: A val property declaration; `init : List PropAccess` lists its dependencies
  (empty list = literal with no dependencies)
- `ObjDecl`: An object with a name and a list of property declarations
- `Program`: A list of object declarations

### Operational Semantics (`Semantics.lean`)
- `Store`: Maps `(ObjName × PropName)` to `Option Value` (None = uninitialized)
- `InitState`: Tracks which objects are uninitialized / initializing / initialized
- `InitOrder`: A permutation of object names giving the lazy init trigger order
- `step`: Single-step initialization semantics
- `hasUninitRead`: Whether a given init order leads to reading an uninitialized property

### Dependency Graph (`Graph.lean`)
- `Node`: Qualifier, Property, EndInit nodes
- `EdgeKind`: Access, HappensBefore, MayHappenBefore
- `DepGraph`: Collection of nodes and typed edges
- `MixedReachable`: Reachability via any edge type
- `HasCycleThrough`: A property node lies on a mixed-edge cycle crossing entity boundaries

### Graph Construction (`Construction.lean`)
- `buildGraph`: Constructs the dependency graph from a program
- Adds happens-before edges for declaration order within objects
- Adds access edges for property references in initializers
- Adds may-happen-before edges for cross-object lazy init triggers

### Analysis Theorems (`Analysis.lean`)
- **Soundness**: If `buildGraph P` has no problematic cycle through property `u`,
  then for all initialization orders, `u` is never read uninitialized.
- **Completeness**: If `buildGraph P` has a problematic cycle through property `u`,
  then there exists an initialization order where `u` is read uninitialized.
- **Mutual trigger cycle characterization**: A mixed-edge cycle crossing two
  entity boundaries in the dependency graph is equivalent to mutual transitive
  triggering between those entities.  This is a necessary condition for
  deadlock under concurrent lazy initialization, but no concurrency model
  is formalized.

## Key Examples from the Document

### Example 1: Mutual dependencies (both uninitialized)
```
object A { val a = B.d; val b = 1 }
object B { val c = A.b; val d = 2 }
```
Both `A.a` and `B.c` can be uninitialized depending on init order.

### Example 2: Asymmetric dependencies (one uninitialized)
```
object A { val a = B.c; val b = 1 }
object B { val c = 2; val d = A.a }
```
Only `B.d` can be uninitialized (when A is initialized first, `B.c` is not yet
initialized when `A.a` reads it... actually `B.c = 2` has no dependency, so
`B.d = A.a` triggers A's init, and A.a reads B.c which may not be initialized).

## Extensions (not yet formalized)
- Init blocks and function declarations
- Files (TopLevelNode)
- Enum entries and companion objects (ClinitNode)
- Inheritance and supertype constructor chains
- Instance tracking
