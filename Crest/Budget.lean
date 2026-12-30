module
public import Crest.RoundDown

/-! A square inequality and the saving obtained by a larger mark difference. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma near_square (l : Upper) (w b : ℝ) :
    (2+l.η)*w*b+l.η*b^2 ≤ (1+99*l.η)*w^2+(1-2*l.η)*b^2 := by
  have z : 0 ≤ 1-4*l.η := by linarith [l.η1]
  have y := mul_nonneg z (sq_nonneg (w-b))
  have j := mul_nonneg l.hη.le (sq_nonneg (2*b-9*w))
  have k := mul_nonneg l.hη.le (sq_nonneg w)
  linarith only [y,j,k]

lemma slope_budget (p : l.Ready s) (b0 : 0 < b) (ub : b ≤ 20) :
    (2+l.η)*W s*b+l.η*b^2 ≤ (1+99*l.η)*W s^2+(1-l.η)*b^2/(1+b) := by
  have w := Wpos s
  rcases le_total b l.η with h | h
  · apply (l.near_square (W s) b).trans
    apply add_le_add_right
    rw [le_div_iff₀ (by positivity)]
    have j : (1-2*l.η)*(1+b) ≤ 1-l.η := by nlinarith [l.hη]
    linarith only [mul_le_mul_of_nonneg_right j (sq_nonneg b)]
  have u : W s ≤ b/1000 := by linarith [p.tiny]
  have j := mul_le_mul_of_nonneg_right u b0.le
  have k := mul_le_mul_of_nonneg_right l.η1 (sq_nonneg b)
  have m := mul_le_mul_of_nonneg_right l.η1 (mul_pos w b0).le
  have z : b^2/25 ≤ (1-l.η)*b^2/(1+b) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [k,mul_le_mul_of_nonneg_left ub (sq_nonneg b),sq_nonneg b]
  have i := mul_nonneg l.hη.le (sq_nonneg (W s))
  linarith only [z,i,k,j,m,sq_nonneg b,sq_nonneg (W s)]

lemma rounding_budget (l : Upper) (b0 : 0 < b) (cost : b*u ≤ l.M*(1+b))
    (save : b*(l.M-2) ≤ b*u-l.M) : (1-l.η)*b^2/(1+b)*u ≤ b*u-l.M := by
  apply le_trans _ save
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have a := mul_le_mul_of_nonneg_left cost (show 0 ≤ (1-l.η)*b by
    exact mul_nonneg (by linarith [l.η1]) b0.le)
  have d := mul_le_mul_of_nonneg_right l.many (show 0 ≤ b*(1+b) by positivity)
  linarith only [a,d]
end Upper

end Crest
