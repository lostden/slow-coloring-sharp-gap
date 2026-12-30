module
public import Crest.RoundDown

/-! A uniform bound valid up to and across the transition. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma mild_slope (l : Upper) (h : b ≤ 2*l.c*W s) : b ≤ W s/1000 := by
  linarith only [h,mul_le_mul_of_nonneg_right l.c_small (Wpos s).le,Wpos s]

lemma mild_time (l : Upper) (b0 : 0 < b) (h : b ≤ 2*l.c*W s) :
    (2+l.η)*W s*b + l.η*b^2 ≤ W s^2/10 := by
  have w := Wpos s
  have g := l.mild_slope h
  have a := mul_le_mul_of_nonneg_left g w.le
  have d := pow_le_pow_left₀ b0.le g 2
  have j := mul_le_mul_of_nonneg_right l.η1 (mul_pos w b0).le
  have k := mul_le_mul_of_nonneg_right l.η1 (sq_nonneg b)
  linarith only [a,d,j,k,sq_nonneg (W s)]

lemma mild_slack (p : l.Ready s) (b0 : 0 < b) (h : b ≤ 2*l.c*W s)
    (u0 : 0 ≤ u) (lb : 1 ≤ b*(u+1)) : 1 ≤ b*u + W s^2*u/10 := by
  have w := Wpos s
  have g := l.mild_slope h
  have z : 1/2 ≤ b*u := by linarith [p.small]
  have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b0.le g 2) u0
  have k := mul_le_mul_of_nonneg_left z b0.le
  linarith only [j,k,b0,lb]

lemma mild_cost (l : Upper) (lo : l.c*W s ≤ b) (u0 : 0 ≤ u)
    (ub : b*u ≤ 1) : 3/4*l.c*W s^3*u^2 ≤ 3/4*W s^2*u := by
  have a := (mul_le_mul_of_nonneg_right lo u0).trans ub
  linarith only [mul_le_mul_of_nonneg_right a (mul_nonneg (sq_nonneg (W s)) u0)]

lemma mild_change (p : l.Ready s) (a : Step s t u l.θ) (short : W s^2*u ≤ 6)
    (h : U s ≤ q) (uq : u ≤ q) (z : l.G s (q-U s) ≤ 2*l.c*W s) :
    l.profile t (q-u) + l.G s (q-U s)*u ≤ l.profile s q +
      3/4*l.c*W s^3*u^2 + W s^2*u/10 := by
  have w := Wpos s
  have c := l.hc
  have v := a.positive
  rcases le_total (q-u) (U s) with y | y
  · have j := mul_le_mul_of_nonneg_right l.c_small (show 0 ≤ W s^2*u by positivity)
    linarith only [crossing p a short h y uq,j,show 0 ≤ W s^2*u by positivity]
  have g := mul_le_mul_of_nonneg_right (l.mild_time (l.slope_pos s (sub_nonneg.mpr h)) z) v
  have k := mul_le_mul_of_nonneg_right (show l.k ≤ 3/4*l.c by linarith [l.k_small])
    (show 0 ≤ W s^3*u^2 by positivity)
  linarith only [ramp_step p a short y,g,k]
end Upper

end Crest
