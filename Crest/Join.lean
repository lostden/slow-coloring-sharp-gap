module
public import Crest.Value

/-! Separating the two possible types of Painter reply in a join. -/
@[expose] public section
namespace Crest
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {A B S M I X Y : Finset V}
  {n m j k r t a b : ℕ}

structure Join (G : Graph V) (A B : Finset V) : Prop where
  apart : Disjoint A B
  right : Free G B
  edges : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → G.Adj x y

structure Bip (G : Graph V) (A B : Finset V) : Prop extends Join G A B where
  left : Free G A

omit [DecidableEq V] in
lemma Join.sub (g : Join G A B) (u : X ⊆ A) (v : Y ⊆ B) : Join G X Y :=
  ⟨g.apart.mono u v,g.right.sub v,fun _ i _ j => g.edges (u i) (v j)⟩

omit [DecidableEq V] in
lemma Bip.sub (g : Bip G A B) (u : X ⊆ A) (v : Y ⊆ B) : Bip G X Y :=
  ⟨g.toJoin.sub u v,g.left.sub u⟩

lemma Join.outside (g : Join G A B) (y : Y ⊆ B) :
    (A ∪ B) \ Y = A ∪ (B \ Y) := by
  ext v
  simp only [mem_sdiff,mem_union]
  have t : v ∈ A → v ∈ Y → False := fun i j => disjoint_left.mp g.apart i (y j)
  tauto

lemma Join.inside (g : Join G A B) (x : X ⊆ A) :
    (A ∪ B) \ X = (A \ X) ∪ B := by
  ext v
  simp only [mem_sdiff,mem_union]
  have t : v ∈ X → v ∈ B → False := fun i j => disjoint_left.mp g.apart (x i) j
  tauto

lemma Join.decompose (g : Join G A B) (w : Win G (A ∪ B) k) (p : 0 < k) :
    ∃ X ⊆ A, ∃ Y ⊆ B, (X.Nonempty ∨ Y.Nonempty) ∧
      (Y.Nonempty → Win G (A ∪ (B \ Y)) (k-X.card)) ∧
      ∀ I ⊆ X, I.Nonempty → Free G I → Win G ((A \ I) ∪ B) (k + I.card - (X.card+Y.card)) := by
  cases w with
  | zero => omega
  | @play _ M _ m e r =>
    let X := M ∩ A
    let Y := M ∩ B
    have u : X ⊆ A := inter_subset_right
    have v : Y ⊆ B := inter_subset_right
    have eq : M = X ∪ Y := by
      rw [show X ∪ Y = M ∩ (A ∪ B) by rw [inter_union_distrib_left]]
      exact (inter_eq_left.mpr m).symm
    have c : M.card = X.card + Y.card := by rw [eq,card_union_of_disjoint (g.apart.mono u v)]
    refine ⟨X,u,Y,v,?_,?_,?_⟩
    · rw [eq] at e
      exact union_nonempty.mp e
    · intro n
      have z := r Y inter_subset_left n (g.right.sub v)
      rw [g.outside v,c,show k + Y.card - (X.card + Y.card) = k-X.card by omega] at z
      exact z
    · intro I i e f
      have z := r I (i.trans inter_subset_left) e f
      rw [g.inside (i.trans u),c] at z
      exact z

lemma Join.mark (g : Join G A B) (u : X ⊆ A) (v : Y ⊆ B) (e : X.Nonempty ∨ Y.Nonempty)
    (y : Y.Nonempty → Win G (A ∪ (B \ Y)) (k-X.card))
    (x : ∀ I ⊆ X, I.Nonempty → Free G I → Win G ((A \ I) ∪ B) (k+I.card-(X.card+Y.card))) :
    Win G (A ∪ B) k := by
  refine .play (union_subset_union u v) (union_nonempty.mpr e) ?_
  intro I i n f
  rw [card_union_of_disjoint (g.apart.mono u v)]
  by_cases j : I ⊆ X
  · rw [g.inside (j.trans u)]
    exact x I j n f
  obtain ⟨z,a,b⟩ := not_subset.mp j
  have c := (mem_union.mp (i a)).resolve_left b
  have sub : I ⊆ Y := by
    intro t m
    exact (mem_union.mp (i m)).resolve_left (fun l => f m a (g.edges (u l) (v c)))
  have h := y ⟨z,c⟩
  have t := card_le_card sub
  rw [g.outside (sub.trans v)]
  exact (h.mono (union_subset_union (by rfl)
    (sdiff_subset_sdiff (by rfl) sub))).down (by omega)

lemma Bip.mark (g : Bip G A B) (u : X ⊆ A) (v : Y ⊆ B) (e : X.Nonempty)
    (y : Win G (A ∪ (B \ Y)) (k-X.card))
    (x : Win G ((A \ X) ∪ B) (k-Y.card)) : Win G (A ∪ B) k := by
  refine g.toJoin.mark u v (.inl e) (fun _ => y) ?_
  intro I i _ _
  have := card_le_card i
  exact (x.mono (union_subset_union (sdiff_subset_sdiff (by rfl) i) (by rfl))).down (by omega)

end Crest
