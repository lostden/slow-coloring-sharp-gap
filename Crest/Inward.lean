module
public import Crest.Center

/-! A bid that could defeat the outward response must be short. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Lower
variable {l : Lower}

lemma Ready.short (R : l.Ready s) (q0 : 0 ≤ q) (h : q ≤ 2*U s) (v0 : 0 ≤ v)
    (e0 : 0 ≤ u-v) (small : u-v ≤ l.L s q)
    (p : l.L s (q+v)-l.L s q ≤ u-v) : u ≤ l.η/100*X s := by
  have w := Wpos s
  have b := l.hb
  have cheap : l.c * (l.b*W s^2) ≤ W s := by
    have a := R.steep (Unn (show 0 ≤ s by linarith [R.one]))
    simp only [E,mul_zero,exp_zero,mul_one] at a
    linarith
  have pay : l.c * (l.b*W s^2) * v ≤ u-v := by
    rcases le_total q (U s) with j|j
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (l.E_low s q0) (show 0 ≤ l.b*W s^2 by positivity)) v0).trans (R.charge j v0 p)
    rw [l.L_out j,l.L_out (by linarith : U s ≤ q+v)] at p
    linarith only [p,mul_le_mul_of_nonneg_right cheap v0]
  have m := mul_le_mul_of_nonneg_right (show l.c * (l.b*W s^2) ≤ 1 by
    linarith [R.slow]) e0
  have cap : l.c * (l.b*W s^2) * u ≤ 18*W s^2 * X s := by
    linarith only [m,pay,small,R.inside h,WWX s]
  have hc : 0 < l.c := by linarith [l.hc]
  apply le_of_mul_le_mul_left _ (show 0 < l.c*(l.b*W s^2) by positivity)
  have x0 := Xnn (show 0 ≤ s by linarith [R.one])
  have z := mul_le_mul_of_nonneg_right l.big (mul_nonneg (sq_nonneg (W s)) x0)
  linarith only [z,cap,mul_nonneg (sq_nonneg (W s)) x0]

lemma Ready.inward (R : l.Ready s) (t0 : 0 ≤ t) (time : X s-X t = u)
    (q0 : 0 ≤ q) (h : q ≤ 2*U s) (v0 : 0 ≤ v)
    (e1 : 1 ≤ u-v) (small : u-v ≤ l.L s q)
    (p : l.L s (q+v)-l.L s q ≤ u-v) :
    l.L s q ≤ l.L t (max (q-u) 0)+(u-v) := by
  have short := R.short q0 h v0 (show 0 ≤ u-v by linarith) small p
  have A := time_step (show 0 < s by linarith [R.one]) t0 l.hη
    (show l.η ≤ 1 by linarith [l.hη1]) R.large (show 0 ≤ u by linarith) short time
  rcases le_total q (U s) with j|j
  · exact R.inner_drop A q0 j v0 e1 p
  rw [l.L_out j,l.L_out (by linarith : U s ≤ q+v)] at p
  exact (R.outer_drop A j v0 (by linarith)).trans
    (add_le_add_left (l.L_mono t (le_max_left (q-u) 0)) _)

end Lower

end Crest
