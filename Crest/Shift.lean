module
public import Crest.Slope

/-! Bounding the effect of the change in the two coefficients and the moving boundary. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma shift_cost (l : Upper) (s : ℝ) (r0 : 0 ≤ r) :
    l.c*l.θ*W s^4*r + 7*l.k*l.θ*W s^6*r^2 ≤ l.η*(l.G s r)^2 := by
  have w := Wpos s
  have c := l.hc
  have j := l.hk
  have b := l.hη
  have e := mul_le_mul_of_nonneg_right l.θ1
    (show 0 ≤ l.c*W s^4*r+7*l.k*W s^6*r^2 by positivity)
  unfold G
  linarith only [e,show 0 ≤ l.η*l.c^2*W s^2 by positivity,
    show 0 ≤ l.η*l.c*l.k*W s^4*r by positivity,show 0 ≤ l.η*l.k^2*W s^6*r^2 by positivity]

lemma shift_earlier (a : Step s t u l.θ) (d0 : 0 ≤ d) (h : d ≤ r) :
    l.R t d ≤ l.R s d + l.η*(l.G s r)^2*u := by
  have w := Wpos s
  have c := l.hc
  have j := l.hk
  have b := l.hθ
  have z := a.positive
  have a1 := mul_le_mul a.rise h d0 (by positivity)
  have a2 := mul_le_mul (cubic_rise a) (pow_le_pow_left₀ d0 h 2) (sq_nonneg _) (by positivity)
  have a3 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr a.order) c.le
  have a4 := mul_le_mul_of_nonneg_right (l.shift_cost s (d0.trans h)) z
  unfold R
  linarith only [a3,a4,mul_le_mul_of_nonneg_left a1 c.le,mul_le_mul_of_nonneg_left a2 j.le]

lemma shift_width (p : l.Ready s) (a : Step s t u l.θ) :
    0 ≤ U s-U t ∧ U s-U t ≤ (2+l.η)*W s*u ∧ (2+l.η)*W s*u ≤ u := by
  have w := Wpos s
  have j := a.positive
  have b : (2+l.η)*W s ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right l.η1 w.le,p.small]
  have m := mul_le_mul_of_nonneg_right l.θ_small (show 0 ≤ W s*u by positivity)
  exact ⟨(show 0 ≤ 2*W s*u by positivity).trans a.widthLo, by linarith only [m,a.widthHi],
    by linarith only [mul_le_mul_of_nonneg_right b j]⟩
end Upper

end Crest
