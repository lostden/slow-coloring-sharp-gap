module
public import Crest.Unique

/-! A quantitative count for exceptions to simultaneous ties at a fixed distance. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {i j m n B : ℕ}

lemma same_square (p : i ≤ j) (a : D i i = D j j)
    (x y : ℕ) (l : i ≤ y) (r : y ≤ x) (h : x ≤ j) :
    D x y = D j j := by
  have z := terrace p a
  have e := D_far r h
  have u := D_near (show i-1 ≤ y by omega) (by omega : y ≤ j)
  exact le_antisymm ((e.trans u).trans z.le) (a.ge.trans
    ((diag_mono (show i ≤ x by omega)).trans (diag_low x y)))

lemma all_tied (s : score (i+2*B) i = score (i+B) (i+B)) (p : j ≤ B) :
    score (i+B+j) (i+B-j) = score (i+B) (i+B) := by
  have e := (tied (by omega) (by omega) (by omega)).mp s
  apply (tied (by omega) (by omega) (by omega)).mpr
  have h1 := D_far (show i+B-j ≤ i+B+j by omega) (show i+B+j ≤ i+2*B by omega)
  have h2 := D_near (show i ≤ i+B-j by omega) (show i+B-j ≤ i+2*B by omega)
  exact le_antisymm ((h1.trans h2).trans e.le)
    ((diag_mono (by omega : i+B ≤ i+B+j)).trans (diag_low _ _))

noncomputable def exceptions (B N : ℕ) : Finset ℕ :=
  (range N).filter fun i => score (i+2*B) i ≠ score (i+B) (i+B)

lemma except_loss (i B : ℕ) :
    (if score (i+2*B) i ≠ score (i+B) (i+B) then (1:ℝ) else 0) ≤
      D (2*B+i) (2*B+i)-D i i := by
  have a : i ≤ 2*B+i := by omega
  split
  next bad =>
    have f : D i i < D (2*B+i) (2*B+i) := by
      apply lt_of_le_of_ne (diag_mono a)
      intro u
      apply bad
      apply (tied (by omega) (by omega) (by omega)).mpr
      rw [same_square a u (i+2*B) i (by omega) (by omega) (by omega),
        same_square a u (i+B) (i+B) (by omega) (by omega) (by omega)]
    linarith only [jump f]
  exact sub_nonneg.mpr (diag_mono a)

lemma telescoping (f : ℕ → ℝ) (n m : ℕ) :
    ∑ i ∈ range n, (f (m+i) - f i) = ∑ i ∈ range m, (f (n+i) - f i) := by
  rw [sum_sub_distrib,sum_sub_distrib]
  have z := sum_range_add f m n
  rw [Nat.add_comm m n,sum_range_add f n m] at z
  linarith

theorem exception_bound (B N : ℕ) :
    ((exceptions B N).card:ℝ) ≤ 2*B*D (N+2*B) (N+2*B) := by
  unfold exceptions
  rw [← sum_boole]
  apply (sum_le_sum (s:=range N) (fun i _ => except_loss i B)).trans
  rw [telescoping (fun i => D i i) N (2*B)]
  have j := sum_le_card_nsmul (range (2*B)) (fun i => D (N+i) (N+i) - D i i)
    (D (N+2*B) (N+2*B)) (by
      intro i u
      have g := mem_range.mp u
      exact (sub_le_self _ (D_nn i i)).trans (diag_mono (by omega)))
  simpa [nsmul_eq_mul] using j

end Crest
