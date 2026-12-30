module
public import Crest.Budget

/-! Paying for the large difference when the local slope is higher. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma no_crossing (l : Upper) (z : 2*l.c*W s ≤ l.G s (q-U s))
    (sh : W s^2*u ≤ 1) : U s ≤ q-u := by
  have k := l.hk
  have w := Wpos s
  have a : l.c ≤ 2*l.k*W s^2*(q-U s) := by
    apply le_of_mul_le_mul_left _ w
    unfold G at z
    linarith only [z]
  apply le_of_mul_le_mul_left _ (show 0 < l.k*W s^2 by positivity)
  linarith only [a,mul_le_mul_of_nonneg_left sh k.le,l.k_small,k]

lemma curvature (l : Upper) (lo : l.c*W s ≤ b) (u0 : 0 ≤ u) (cost : b*u ≤ 21*l.M) :
    l.k*W s^3*u^2 ≤ l.η*W s^2*u := by
  have k := l.hk
  have c := l.hc
  have a : l.k*W s*u ≤ l.η := by
    apply le_of_mul_le_mul_left _ c
    have f := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right lo u0).trans cost) k.le
    linarith only [l.k_tiny,f,mul_le_mul_of_nonneg_left l.c1 c.le,sq_nonneg l.c]
  linarith only [mul_le_mul_of_nonneg_right a (mul_nonneg (sq_nonneg (W s)) u0)]

lemma steep_change (p : l.Ready s) (a : Step s t u l.θ)
    (h : U s ≤ q) (z : 2*l.c*W s ≤ l.G s (q-U s)) (ub : l.G s (q-U s) ≤ 20)
    (lo : l.G s (q-U s)*(l.M-2) ≤ l.G s (q-U s)*u-l.M)
    (hi : l.G s (q-U s)*u ≤ l.M*(1+l.G s (q-U s))) :
    l.profile t (q-u) + l.M ≤ l.profile s q + l.amp*W s^2*u := by
  have b0 := l.slope_pos s (sub_nonneg.mpr h)
  have cw := l.slope_low s (sub_nonneg.mpr h)
  have ub1 : l.G s (q-U s)*u ≤ 21*l.M := by
    linarith only [hi,mul_le_mul_of_nonneg_left ub (show 0 ≤ (l.M:ℝ) by positivity)]
  have sh := length_limit p cw a.positive ub1
  have i := ramp_step p a (by linarith) (l.no_crossing z sh)
  have j := l.curvature cw a.positive ub1
  have k := mul_le_mul_of_nonneg_right (slope_budget p b0 ub) a.positive
  have m := l.rounding_budget b0 hi lo
  unfold amp
  linarith only [i,j,k,m]
end Upper

end Crest
