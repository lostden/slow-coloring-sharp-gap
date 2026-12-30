module
public import Crest.Join

/-! An exact threshold recursion. A first effective mark meets both sides. -/
@[expose] public section
namespace Crest
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {A B S M I X Y : Finset V}
  {n m j k r t a b : ℕ}

lemma Bip.opening (g : Bip G A B) (p : 0 < k) (w : Win G (A ∪ B) k) :
    ∃ X ⊆ A, ∃ Y ⊆ B, X.Nonempty ∧ Y.Nonempty ∧
      Win G (A ∪ (B \ Y)) (k-X.card) ∧ Win G ((A \ X) ∪ B) (k-Y.card) := by
  generalize sz : A.card+B.card = n
  induction n using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    obtain ⟨X,u,Y,v,e,l,r⟩ := g.toJoin.decompose w p
    have t : X.Nonempty → Win G ((A \ X) ∪ B) (k-Y.card) := by
      intro f
      have a := r X (by rfl) f (g.left.sub u)
      rwa [show k+X.card-(X.card+Y.card) = k-Y.card by omega] at a
    by_cases x : X.Nonempty
    · by_cases y : Y.Nonempty
      · exact ⟨X,u,Y,v,x,y,l y,t x⟩
      have a := t x
      rw [not_nonempty_iff_eq_empty.mp y,card_empty,Nat.sub_zero] at a
      have := card_pos.mpr x
      have := card_split u
      obtain ⟨U,c,W,d,q,m,b,h⟩ :=
        ih _ (by show (A \ X).card + B.card < n; omega) (g.sub sdiff_subset (by rfl)) a rfl
      exact ⟨U,c.trans sdiff_subset,W,d,q,m,b.mono (union_subset_union sdiff_subset (by rfl)),
        h.mono (union_subset_union (sdiff_subset_sdiff sdiff_subset (by rfl)) (by rfl))⟩
    · have y := e.resolve_left x
      have a := l y
      rw [not_nonempty_iff_eq_empty.mp x,card_empty,Nat.sub_zero] at a
      have := card_pos.mpr y
      have := card_split v
      obtain ⟨U,c,W,d,q,m,b,h⟩ :=
        ih _ (by show A.card + (B \ Y).card < n; omega) (g.sub (by rfl) sdiff_subset) a rfl
      exact ⟨U,c,W,d.trans sdiff_subset,q,m,
        b.mono (union_subset_union (by rfl) (sdiff_subset_sdiff sdiff_subset (by rfl))),
        h.mono (union_subset_union (by rfl) sdiff_subset)⟩

lemma Free.no_excess (g : Free G A) (w : Win G A k) : k = 0 := by
  have := Price.free g _ w
  omega

end Crest
