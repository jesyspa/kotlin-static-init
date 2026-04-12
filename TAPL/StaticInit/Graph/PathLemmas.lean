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

/-- Helper: path from property `i` to `endInit`, given `i < obj.props.length`. -/
private lemma hb_path_prop_to_endInit_aux (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) :
    ∀ gap i, gap = obj.props.length - 1 - i → i < obj.props.length →
    ∃ path, (buildGraph P).MixedPath
      (.property objIdx i) (.endInit objIdx) path := by
  intro gap
  induction gap with
  | zero =>
    intro i hGap hi
    have : i = obj.props.length - 1 := by omega
    subst this
    exact ⟨_, .cons _ _ _ _ (hb_last_endInit P objIdx obj hObj (by omega)) (.nil _)⟩
  | succ g ih =>
    intro i hGap hi
    have hCons := hb_consecutive P objIdx obj hObj i (by omega)
    obtain ⟨path, hPath⟩ := ih (i + 1) (by omega) (by omega)
    exact ⟨.property objIdx (i + 1) :: path, .cons _ _ _ _ hCons hPath⟩

lemma hb_path_qualifier_to_endInit (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) :
    ∃ path, (buildGraph P).MixedPath
      (.qualifier objIdx) (.endInit objIdx) path := by
  cases hLen : obj.props.length with
  | zero =>
    exact ⟨_, .cons _ _ _ _ (hb_qualifier_endInit_empty P objIdx obj hObj
      (List.length_eq_zero_iff.mp hLen)) (.nil _)⟩
  | succ n =>
    have hFirst := hb_qualifier_first P objIdx obj hObj (by omega)
    obtain ⟨path, hPath⟩ := hb_path_prop_to_endInit_aux P objIdx obj hObj
      n 0 (by omega) (by omega)
    exact ⟨.property objIdx 0 :: path, .cons _ _ _ _ hFirst hPath⟩

/-- For any property index in an object, there is a path from that property to
    `(.endInit objIdx)`. -/
lemma hb_path_prop_to_endInit (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) (propIdx : Nat) (hProp : propIdx < obj.props.length) :
    ∃ path, (buildGraph P).MixedPath
      (.property objIdx propIdx) (.endInit objIdx) path :=
  hb_path_prop_to_endInit_aux P objIdx obj hObj
    (obj.props.length - 1 - propIdx) propIdx (by omega) hProp

/-- For any property index in an object, there is a path from `(.qualifier objIdx)`
    to that property. -/
lemma hb_path_qualifier_to_prop (P : Program) (objIdx : Nat) (obj : ObjDecl)
    (hObj : P[objIdx]? = some obj) (propIdx : Nat) (hProp : propIdx < obj.props.length) :
    ∃ path, (buildGraph P).MixedPath
      (.qualifier objIdx) (.property objIdx propIdx) path := by
  have hFirst := hb_qualifier_first P objIdx obj hObj (by omega)
  suffices h : ∀ i, i < obj.props.length → ∃ path, (buildGraph P).MixedPath
      (.property objIdx 0) (.property objIdx i) path from by
    obtain ⟨path, hPath⟩ := h propIdx hProp
    exact ⟨.property objIdx 0 :: path, .cons _ _ _ _ hFirst hPath⟩
  intro i hi
  induction i with
  | zero => exact ⟨[], .nil _⟩
  | succ i ih =>
    have hCons := hb_consecutive P objIdx obj hObj i (by omega)
    obtain ⟨path, hPath⟩ := ih (by omega)
    exact ⟨path ++ [.property objIdx (i + 1)],
      hPath.append (.cons _ _ _ _ hCons (.nil _))⟩

end TAPL.StaticInit
