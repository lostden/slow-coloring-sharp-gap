module
public import Crest.Drift

/-! Rounding the real bid lengths and bounding the relevant exponentials. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

/-- Discretize a step of prescribed size at scale d. -/
lemma cut_step (d0 : 0 < d) (b : d ≤ a) :
    ∃ v : ℕ, 0 < v ∧ d*v ≤ a ∧ a ≤ d*((v:ℝ)+1) := by
  have a0 := d0.trans_le b
  have one : 1 ≤ a/d := (one_le_div d0).mpr b
  refine ⟨⌊a/d⌋₊, Nat.le_floor (by simpa using one),?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ d0).mp (Nat.floor_le (by positivity))
  · rw [mul_comm]
    exact (div_le_iff₀ d0).mp (Nat.lt_floor_add_one _).le

lemma cover_step (d0 : 0 < d) (h : d ≤ 1/4) :
    ∃ v : ℕ, 0 < v ∧ 1 ≤ d*v ∧ d*v ≤ 3/2 ∧ d*((v:ℝ)+1) ≤ 2 := by
  let v := ⌈1/d⌉₊
  have a : 1 ≤ d*v := by
    rw [mul_comm]
    exact (div_le_iff₀ d0).mp (Nat.le_ceil _)
  have b : d*v ≤ 1+d := by
    have z := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 1/d)).le d0.le
    rw [mul_add,mul_one,mul_div_cancel₀ _ d0.ne'] at z
    exact z
  refine ⟨v,?_,a,by linarith,by linarith⟩
  by_contra! bad
  rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,mul_zero] at a
  norm_num at a

lemma exp_three_halves : exp (3/2) ≤ 8 := by
  have h : exp (1/2) ≤ 2 := by linarith [exp_short (u:=1/2) (by norm_num) (by norm_num)]
  have z := pow_le_pow_left₀ (exp_pos _).le h 3
  rw [← exp_nat_mul] at z
  norm_num at z
  exact z

lemma exp_five : exp 5 ≤ 1024 := by
  have h : exp (1/2) ≤ 2 := by linarith [exp_short (u:=1/2) (by norm_num) (by norm_num)]
  have z := pow_le_pow_left₀ (exp_pos _).le h 10
  rw [← exp_nat_mul] at z
  norm_num at z
  exact z

lemma exp_four_ge : 17 ≤ exp 4 := by
  have h : 3/2 ≤ exp (1/2) := by linarith [add_one_le_exp (1/2)]
  have z := pow_le_pow_left₀ (by norm_num) h 8
  rw [← exp_nat_mul] at z
  norm_num at z
  linarith
end Upper

end Crest
