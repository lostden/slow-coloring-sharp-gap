module
public import Crest.Drift

/-! The slope of the continuation and its change with the clock. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma slope_low (l : Upper) (s : ℝ) (r0 : 0 ≤ r) : l.c * W s ≤ l.G s r := by
  have w := Wpos s
  have k := l.hk
  unfold G
  exact le_add_of_nonneg_right (by positivity)

lemma slope_pos (l : Upper) (s : ℝ) (r0 : 0 ≤ r) : 0 < l.G s r :=
  (mul_pos l.hc (Wpos s)).trans_le (l.slope_low s r0)

lemma slope_high (l : Upper) (s0 : 0 ≤ s) (h : l.k*W s^3*q ≤ 8) :
    l.G s (q-U s) ≤ 20 := by
  have k := l.hk
  have w := Wpos s
  have w1 : W s ≤ 1 := by unfold W; rw [exp_le_one_iff]; linarith
  have b := mul_le_mul_of_nonneg_left w1 l.hc.le
  have c := mul_le_mul_of_nonneg_left (Unn s0) (show 0 ≤ l.k*W s^3 by positivity)
  unfold G
  linarith only [h,c,b,l.c_small]

lemma cubic_rise (a : Step s t u l.θ) :
    W t^3-W s^3 ≤ 7*l.θ*W s^6*u := by
  have w := Wpos s
  have v := Wpos t
  have z := a.positive
  have b := l.hθ
  have f : W t^2+W t*W s+W s^2 ≤ 7*W s^2 := by
    nlinarith [a.sped]
  have g := mul_le_mul a.rise f (by positivity) (by positivity)
  linarith only [g]
end Upper

end Crest
