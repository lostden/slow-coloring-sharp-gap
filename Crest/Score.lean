module
public import Crest.Model

/-! The numerical two-pile game, including empty sides. -/
@[expose] public section
namespace Crest
open Finset

variable {V : Type*} [DecidableEq V] {G : Graph V} {A B : Finset V}
  {u v i j k x y : ℕ}

lemma model_max (w : Win (model x) (range x ∪ rightPart x y) k) : k ≤ F x y := by
  have h := (model_value x y).1 _ w
  rw [card_union_of_disjoint (model_bip x y).apart,card_range,right_size] at h
  unfold F
  omega

lemma Bip.win_iff (g : Bip G A B) : Win G (A ∪ B) k ↔ k ≤ F A.card B.card := by
  constructor
  · intro w
    exact model_max (g.transport (model_bip _ _) (by simp) (by simp [right_size]) w)
  · intro p
    exact (model_bip A.card B.card).transport g (by simp) (by simp [right_size])
      ((model_win _ _).1.down p)

lemma Bip.exact (g : Bip G A B) : Exact G (A ∪ B) (score A.card B.card) := by
  rw [(model_win _ _).2]
  constructor
  · intro k h
    rw [card_union_of_disjoint g.apart]
    exact Nat.add_le_add_left (g.win_iff.mp h) _
  · exact ⟨_,by rw [card_union_of_disjoint g.apart],g.win_iff.mpr le_rfl⟩

lemma F_mono (h : x ≤ i) (t : y ≤ j) : F x y ≤ F i j :=
  model_max ((model_bip x y).transport (model_bip i j)
    (by simpa using h) (by simpa only [right_size] using t) (model_win _ _).1)

lemma F_symm (x y : ℕ) : F x y = F y x := by
  have aux (r s : ℕ) : F r s ≤ F s r := by
    have w := (model_win r s).1
    rw [union_comm] at w
    have t := (model_bip r s).swap.win_iff.mp w
    simpa only [right_size,card_range] using t
  exact Nat.le_antisymm (aux _ _) (aux _ _)

@[simp] lemma F_zero (x : ℕ) : F x 0 = 0 := by
  have w := (model_win x 0).1
  rw [card_eq_zero.mp (right_size x 0),union_empty] at w
  exact (model_bip x 0).left.no_excess w

@[simp] lemma zero_F (x : ℕ) : F 0 x = 0 := by rw [F_symm,F_zero]

lemma opening (p : 0 < F x y) :
    ∃ u v, 0 < u ∧ u ≤ x ∧ 0 < v ∧ v ≤ y ∧
      F x y ≤ F (x-u) y + v ∧ F x y ≤ F x (y-v) + u := by
  have g := model_bip x y
  obtain ⟨X,i,Y,j,a,b,r,l⟩ := g.opening p (model_win _ _).1
  have s := (g.sub sdiff_subset (by rfl)).win_iff.mp l
  have t := (g.sub (by rfl) sdiff_subset).win_iff.mp r
  have := card_split i
  have := card_split j
  have := card_range x
  have := right_size x y
  rw [show (range x \ X).card = x-X.card by omega, right_size] at s
  rw [show (rightPart x y \ Y).card = y-Y.card by omega, card_range] at t
  exact ⟨_,_,card_pos.mpr a,by omega,card_pos.mpr b,by omega,by omega,by omega⟩

lemma bid (hu : 0 < u) (ux : u ≤ x) (vy : v ≤ y)
    (h : k ≤ F (x-u) y + v) (t : k ≤ F x (y-v) + u) : k ≤ F x y := by
  have g := model_bip x y
  obtain ⟨X,i,a⟩ := exists_subset_card_eq (s := range x) (n := u) (by simpa using ux)
  obtain ⟨Y,j,b⟩ := exists_subset_card_eq (s := rightPart x y) (n := v)
    (by simpa only [right_size] using vy)
  have := card_split i
  have := card_split j
  have := card_range x
  have := right_size x y
  refine model_max (g.mark i j (card_pos.mp (by omega)) ?_ ?_)
  · apply (g.sub (by rfl) sdiff_subset).win_iff.mpr
    rw [show (rightPart x y \ Y).card = y-v by omega, card_range]
    omega
  · apply (g.sub sdiff_subset (by rfl)).win_iff.mpr
    rw [show (range x \ X).card = x-u by omega, right_size]
    omega

end Crest
