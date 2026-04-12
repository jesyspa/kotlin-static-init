/-
# Static Initialization Analysis — Path Lemmas

`MixedPath` combinators, happens-before path constructions within objects,
and cycle-composition helpers.
-/
import TAPL.StaticInit.Graph.Membership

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

/-! ## HB Path Lemmas -/

/-- For any property index in an object, there is a path from that property to
    `(.endInit objIdx)`. -/
lemma hb_path_prop_to_endInit (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) (propIdx : Nat) (hProp : propIdx < obj.props.length) :
    ∃ path, (buildGraph P).MixedPath
      (.property objIdx propIdx) (.endInit objIdx) path := by
  obtain ⟨k, hk⟩ : ∃ k, obj.props.length = propIdx + 1 + k :=
    ⟨obj.props.length - propIdx - 1, by omega⟩
  induction k generalizing propIdx with
  | zero =>
    have h_eq : propIdx = obj.props.length - 1 := by omega
    subst h_eq
    exact ⟨[.endInit objIdx],
      .cons _ _ _ _ (hb_last_endInit P objIdx obj hObj (by omega)) (.nil _)⟩
  | succ n ih =>
    have hNext : propIdx + 1 < obj.props.length := by omega
    obtain ⟨path, hPath⟩ := ih (propIdx + 1) hNext (by omega)
    exact ⟨.property objIdx (propIdx + 1) :: path,
      .cons _ _ _ _ (hb_consecutive P objIdx obj hObj propIdx hNext) hPath⟩

/-- There is a MixedPath from `(.qualifier objIdx)` to `(.endInit objIdx)`. -/
lemma hb_path_qualifier_to_endInit (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) :
    ∃ path, (buildGraph P).MixedPath
      (.qualifier objIdx) (.endInit objIdx) path := by
  cases h : obj.props with
  | nil =>
    exact ⟨[.endInit objIdx],
      .cons _ _ _ _ (hb_qualifier_endInit_empty P objIdx obj hObj h) (.nil _)⟩
  | cons _ _ =>
    have h0 : 0 < obj.props.length := by rw [h]; simp
    obtain ⟨path, hPath⟩ := hb_path_prop_to_endInit P objIdx obj hObj 0 h0
    exact ⟨.property objIdx 0 :: path,
      .cons _ _ _ _ (hb_qualifier_first P objIdx obj hObj h0) hPath⟩

/-- For any property index in an object, there is a path from `(.qualifier objIdx)`
    to that property. -/
lemma hb_path_qualifier_to_prop (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) (propIdx : Nat) (hProp : propIdx < obj.props.length) :
    ∃ path, (buildGraph P).MixedPath
      (.qualifier objIdx) (.property objIdx propIdx) path := by
  induction propIdx with
  | zero =>
    exact ⟨[.property objIdx 0],
      .cons _ _ _ _ (hb_qualifier_first P objIdx obj hObj hProp) (.nil _)⟩
  | succ n ih =>
    obtain ⟨path, hPath⟩ := ih (by omega)
    exact ⟨path ++ [.property objIdx (n + 1)],
      hPath.append (.cons _ _ _ _ (hb_consecutive P objIdx obj hObj n hProp) (.nil _))⟩

end TAPL.StaticInit
