module
public import Crest.Terraces

/-! Uniqueness of even-order part sizes is exactly a jump of the diagonal deficit. -/
@[expose] public section
namespace Crest
open Finset

variable {x y n : ℕ}

lemma D_one_step (n : ℕ) : D (n+1) (n+1) ≤ D n n + 1 := by
  rw [diag_same]
  have h := by_deletion (Nat.le_succ n)
  push_cast at h
  linarith

lemma jump (h : D x x < D y y) : D x x + 1 ≤ D y y := by
  rw [D_value,D_value] at h ⊢
  have k : 4*x+score y y < 4*y+score x x := by
    exact_mod_cast (show 4*(x:ℝ)+score y y < 4*(y:ℝ)+score x x by linarith)
  have z : 4*(x:ℝ)+score y y+1 ≤ 4*(y:ℝ)+score x x := by exact_mod_cast k
  linarith

lemma tied (_s : y ≤ n) (_l : n ≤ x) (e : x+y=2*n) :
    score x y = score n n ↔ D x y = D n n := by
  rw [D_value,D_value]
  have a : (x:ℝ)+y = 2*n := by exact_mod_cast e
  constructor
  · intro t
    rw [t]
    linarith
  · intro t
    exact_mod_cast (show (score x y : ℝ) = score n n by linarith)

/-- Uniqueness among unordered complete bipartite part sizes of order 2n. -/
def Isolated (n : ℕ) : Prop :=
  ∀ x y : ℕ, x+y=2*n → score x y = score n n → x=y

theorem isolated_iff (n : ℕ) : Isolated n ↔ D n n < D (n+1) (n+1) := by
  constructor
  · intro m
    cases n with
    | zero =>
      rw [diag_same]
      norm_num [D]
    | succ n =>
      by_contra! a
      have z := terrace (Nat.le_succ (n+1)) (le_antisymm (diag_mono (by omega)) a)
      rw [Nat.add_sub_cancel] at z
      have f := m (n+1+1) n (by omega)
        ((tied (by omega) (by omega) (by omega)).mpr
          (z.trans (le_antisymm a (diag_mono (by omega)))))
      omega
  · intro h x y eq sc
    by_contra bad
    rcases lt_or_gt_of_ne bad with r|r
    · have a : D y y ≤ D n n := by
        have j : score y x = score n n := by
          rw [(model_win y x).2, F_symm,add_comm y x,← (model_win x y).2,sc]
        rw [← (tied (show x ≤ n by omega) (by omega) (by omega)).mp j]
        exact diag_low _ _
      exact h.not_ge ((diag_mono (by omega)).trans a)
    · have a := diag_low x y
      rw [(tied (by omega) (by omega) eq).mp sc] at a
      exact h.not_ge ((diag_mono (by omega)).trans a)

end Crest
