/-
# Static Initialization Analysis — Path Lemmas

`MixedReachable` and `MixedPath` combinators, happens-before path
constructions within objects, and cycle-composition helpers.
-/
import TAPL.StaticInit.GraphMembership

namespace TAPL.StaticInit

/-! ## Path Composition -/

namespace DepGraph

/-- `MixedReachable` is transitive. -/
lemma MixedReachable.trans {G : DepGraph} {u v w : Node}
    (h₁ : G.MixedReachable u v) (h₂ : G.MixedReachable v w) :
    G.MixedReachable u w := by
  induction h₁ with
  | refl => exact h₂
  | step a b _ hEdge _ ih => exact .step a b w hEdge (ih h₂)

/-- An edge gives reachability. -/
lemma MixedReachable.of_edge {G : DepGraph} {u v : Node}
    (h : G.hasEdge u v) : G.MixedReachable u v :=
  .step u v v h (.refl v)

/-- A `MixedPath` implies `MixedReachable`. -/
lemma MixedReachable.of_path {G : DepGraph} {u v : Node} {path : List Node}
    (h : G.MixedPath u v path) : G.MixedReachable u v := by
  induction h with
  | nil => exact .refl _
  | cons a b c _ hEdge _ ih => exact .step a b c hEdge ih

/-- `MixedReachable` can be converted to a `MixedPath`. -/
lemma MixedReachable.toPath {G : DepGraph} {u v : Node}
    (h : G.MixedReachable u v) :
    ∃ path, G.MixedPath u v path := by
  induction h with
  | refl => exact ⟨[], .nil _⟩
  | step a b _ hEdge _ ih =>
    obtain ⟨path, hPath⟩ := ih
    exact ⟨b :: path, .cons a b _ _ hEdge hPath⟩

/-- Concatenating two `MixedPath`s. -/
lemma MixedPath.append {G : DepGraph} {u v w : Node} {p₁ p₂ : List Node}
    (h₁ : G.MixedPath u v p₁) (h₂ : G.MixedPath v w p₂) :
    G.MixedPath u w (p₁ ++ p₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons a b _ _ hEdge _ ih => exact .cons a b w _ hEdge (ih h₂)

end DepGraph

open DepGraph

/-- Constructing a cycle from two paths through an intermediate node. -/
lemma onMixedCycle_of_edge_and_path {G : DepGraph} {u v : Node}
    (hEdge : G.hasEdge u v)
    {path : List Node}
    (hPath : G.MixedPath v u path) :
    G.onMixedCycle u := ⟨v, path, hEdge, hPath⟩

/-- Constructing a cycle from reachability and a back-edge. -/
lemma onMixedCycle_of_reachable_and_back_edge {G : DepGraph} {u w : Node}
    (hReach : G.MixedReachable u w) (hEdge : G.hasEdge w u) :
    G.onMixedCycle u := by
  cases hReach with
  | refl => exact ⟨u, [], hEdge, .nil _⟩
  | step _ v _ hFirst hRest =>
    obtain ⟨path, hPath⟩ := (hRest.trans (.of_edge hEdge)).toPath
    exact ⟨v, path, hFirst, hPath⟩

/-! ## HB Path Lemmas -/

-- Helper: consecutive pair in zip from index
private lemma zip_cons_mem_of_lt {α : Type*} (p : α) (ps : List α)
    (i : Nat) (hi : i + 1 < (p :: ps).length) :
    ((p :: ps)[i], (p :: ps)[i + 1]) ∈ (p :: ps).zip ps := by
  have hips : i < ps.length := by simp at hi; omega
  have hlen : i < ((p :: ps).zip ps).length := by simp [List.length_zip]; omega
  rw [show (p :: ps)[i + 1] = ps[i] from List.getElem_cons_succ ..,
      show ((p :: ps)[i], ps[i]) = ((p :: ps).zip ps)[i] from List.getElem_zip.symm]
  exact List.getElem_mem hlen

-- Helper: reachability from index i to endInit (backward induction on distance from end)
private lemma idx_reachable_endInit (P : Program) (obj : ObjDecl) (hObj : obj ∈ P)
    (p : PropDecl) (ps : List PropDecl) (hProps : obj.props = p :: ps)
    (i : Nat) (hi : i < (p :: ps).length) :
    (buildGraph P).MixedReachable
      (.property obj.name ((p :: ps)[i]).name) (.endInit obj.name) := by
  generalize hk : (p :: ps).length - 1 - i = k
  induction k generalizing i with
  | zero =>
    have hEq : i = (p :: ps).length - 1 := by omega
    subst hEq
    have : (p :: ps)[(p :: ps).length - 1] = (p :: ps).getLast (by simp) := by
      simp [List.getLast_eq_getElem]
    rw [this]
    exact .of_edge (hb_last_endInit P obj hObj p ps hProps)
  | succ k ih =>
    have hi' : i + 1 < (p :: ps).length := by omega
    have hEdge := hb_consecutive P obj hObj p ps hProps _ _
      (zip_cons_mem_of_lt p ps i hi')
    exact (MixedReachable.of_edge hEdge).trans (ih (i + 1) hi' (by omega))

-- Helper: reachability from head to index i (forward induction)
private lemma idx_reachable_from_head (P : Program) (obj : ObjDecl) (hObj : obj ∈ P)
    (p : PropDecl) (ps : List PropDecl) (hProps : obj.props = p :: ps)
    (i : Nat) (hi : i < (p :: ps).length) :
    (buildGraph P).MixedReachable
      (.property obj.name p.name) (.property obj.name ((p :: ps)[i]).name) := by
  induction i with
  | zero => simp; exact .refl _
  | succ i ih =>
    have hi' : i < (p :: ps).length := by omega
    have hEdge := hb_consecutive P obj hObj p ps hProps _ _
      (zip_cons_mem_of_lt p ps i (by omega))
    exact (ih hi').trans (.of_edge hEdge)

/-- There is a MixedPath from `(.qualifier o)` to `(.endInit o)`. -/
lemma hb_path_qualifier_to_endInit (P : Program) (obj : ObjDecl)
    (hObj : obj ∈ P) :
    ∃ path, (buildGraph P).MixedPath
      (.qualifier obj.name) (.endInit obj.name) path := by
  cases hProps : obj.props with
  | nil =>
    exact ⟨[_], .cons _ _ _ _ (hb_qualifier_endInit_empty P obj hObj hProps) (.nil _)⟩
  | cons p ps =>
    have hFirst := hb_qualifier_first P obj hObj p ps hProps
    have hRest := idx_reachable_endInit P obj hObj p ps hProps 0 (by simp)
    simp at hRest
    exact ((MixedReachable.of_edge hFirst).trans hRest).toPath

/-- For any property in an object, there is a path from that property to
    `(.endInit obj.name)`. -/
lemma hb_path_prop_to_endInit (P : Program) (obj : ObjDecl) (hObj : obj ∈ P)
    (prop : PropDecl) (hProp : prop ∈ obj.props) :
    ∃ path, (buildGraph P).MixedPath
      (.property obj.name prop.name) (.endInit obj.name) path := by
  cases hProps : obj.props with
  | nil => simp [hProps] at hProp
  | cons p ps =>
    have hMem : prop ∈ p :: ps := hProps ▸ hProp
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hMem
    rw [← hget]
    exact (idx_reachable_endInit P obj hObj p ps hProps i hi).toPath

/-- For any property in an object, there is a path from `(.qualifier obj.name)`
    to that property. -/
lemma hb_path_qualifier_to_prop (P : Program) (obj : ObjDecl) (hObj : obj ∈ P)
    (prop : PropDecl) (hProp : prop ∈ obj.props) :
    ∃ path, (buildGraph P).MixedPath
      (.qualifier obj.name) (.property obj.name prop.name) path := by
  cases hProps : obj.props with
  | nil => simp [hProps] at hProp
  | cons p ps =>
    have hMem : prop ∈ p :: ps := hProps ▸ hProp
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hMem
    have hFirst := hb_qualifier_first P obj hObj p ps hProps
    rw [← hget]
    exact ((MixedReachable.of_edge hFirst).trans
      (idx_reachable_from_head P obj hObj p ps hProps i hi)).toPath

/-- For two properties `prop₁`, `prop₂` in the same object with `prop₁` appearing
    at an earlier index, there is a MixedReachable path from `prop₁` to `prop₂`. -/
lemma hb_reachable_prop_to_prop (P : Program) (obj : ObjDecl) (hObj : obj ∈ P)
    (prop₁ prop₂ : PropDecl)
    (i j : Nat) (hij : i ≤ j)
    (p : PropDecl) (ps : List PropDecl) (hProps : obj.props = p :: ps)
    (hj : j < (p :: ps).length)
    (hget₁ : (p :: ps)[i] = prop₁) (hget₂ : (p :: ps)[j] = prop₂) :
    (buildGraph P).MixedReachable
      (.property obj.name prop₁.name) (.property obj.name prop₂.name) := by
  subst hget₁; subst hget₂
  have hi : i < (p :: ps).length := by omega
  induction hij with
  | refl => exact .refl _
  | @step j hij ih =>
    have hj' : j < (p :: ps).length := by omega
    have hEdge := hb_consecutive P obj hObj p ps hProps _ _
      (zip_cons_mem_of_lt p ps j (by omega))
    exact (ih hj').trans (.of_edge hEdge)

end TAPL.StaticInit
