module
public import Crest.Balance

/-! Extremality among all finite bipartite graphs and the exact change at an even order. -/
@[expose] public section
namespace Crest
open Finset

variable {V : Type*} [DecidableEq V] {G H : Graph V} {A B S : Finset V}
  {x y n m k : ℕ}

lemma Win.more_edges (w : Win G S k)
    (e : ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → G.Adj a b → H.Adj a b) : Win H S k := by
  induction w with
  | zero => exact .zero _
  | play sub ne next ih =>
    apply Win.play sub ne
    intro I i p f
    apply ih I i p
    · exact fun _ u _ v a => f u v (e (sub (i u)) (sub (i v)) a)
    · exact fun _ u _ v a => e (sdiff_subset u) (sdiff_subset v) a

def complete (A : Finset V) : Graph V where
  Adj u v := ¬ (u ∈ A ↔ v ∈ A)
  symm := fun h e => h e.symm
  loop := fun _ h => h Iff.rfl

omit [DecidableEq V] in
lemma complete_bip (e : Disjoint A B) : Bip (complete A) A B := by
  have b : ∀ u ∈ B, u ∉ A := fun _ i j => disjoint_left.mp e j i
  exact ⟨⟨e,fun u i v j h => h (iff_of_false (b u i) (b v j)),
    fun u i v j h => b v j (h.mp i)⟩,fun _ i _ j h => h (iff_of_true i j)⟩

lemma graph_bound (e : Disjoint A B) (a : Free G A) (b : Free G B)
    (s : Exact G (A ∪ B) n) : n ≤ score A.card B.card := by
  obtain ⟨_,k,rfl,w⟩ := s
  refine (complete_bip e).exact.1 _ (w.more_edges ?_)
  intro i u j v g t
  change (i ∈ A ↔ j ∈ A) at t
  by_cases r : i ∈ A
  · exact a r (t.mp r) g
  · exact b ((mem_union.mp u).resolve_left r) ((mem_union.mp v).resolve_left (mt t.mpr r)) g

lemma F_balanced (t : y ≤ x) : F x y ≤ F ((x+y+1)/2) ((x+y)/2) := by
  induction x generalizing y with
  | zero =>
    rw [zero_F]
    exact Nat.zero_le _
  | succ x ih =>
    by_cases h : y < x
    · have a := (balance h).trans (ih (y:=y+1) (by omega))
      rwa [show x+1+y = x+(y+1) by omega]
    · rw [show (x+1+y+1)/2 = x+1 by omega,show (x+1+y)/2 = y by omega]

theorem peak (x y : ℕ) : score x y ≤ score ((x+y+1)/2) ((x+y)/2) := by
  rw [(model_win x y).2,(model_win _ _).2]
  rcases le_total y x with h|h
  · have := F_balanced h
    omega
  · have a := F_balanced h
    rw [Nat.add_comm y x,F_symm y x] at a
    omega

theorem bipartite_max (e : Disjoint A B) (a : Free G A) (b : Free G B)
    (s : Exact G (A ∪ B) n) (c : (A ∪ B).card = m) :
    n ≤ score ((m+1)/2) (m/2) := by
  rw [card_union_of_disjoint e] at c
  rw [← c]
  exact (graph_bound e a b s).trans (peak _ _)

theorem peak_even (x : ℕ) : score (x+1) (x+1) = score (x+1) x + 2 := by
  rw [(model_win _ _).2,(model_win (x+1) x).2, even_step]
  omega

end Crest
