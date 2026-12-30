module
public import Crest.Lister

/-! Quantitative size conditions and feasibility of the bids. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

structure Ready (l : Upper) (s : ℝ) : Prop where
  long : 3000 ≤ l.θ*s
  far : 100 ≤ l.k*s
  tiny : W s ≤ l.η/1000
  scale : W s*l.M ≤ l.c/1000

lemma large_enough (l : Upper) : ∀ᶠ s in atTop, l.Ready s := by
  have T : Tendsto (fun s : ℝ => l.θ*s) atTop atTop :=
    tendsto_id.const_mul_atTop l.hθ
  have K : Tendsto (fun s : ℝ => l.k*s) atTop atTop :=
    tendsto_id.const_mul_atTop l.hk
  have w : Tendsto W atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have f : Tendsto (fun s => W s*(l.M:ℝ)) atTop (𝓝 0) := by
    simpa using w.mul_const (l.M:ℝ)
  filter_upwards [T.eventually (eventually_ge_atTop 3000),
    K.eventually (eventually_ge_atTop 100),
    w.eventually (Iio_mem_nhds (show 0 < l.η/1000 by linarith [l.hη])),
    f.eventually (Iio_mem_nhds (show 0 < l.c/1000 by linarith [l.hc]))] with s hs h0 h1 h2
  exact ⟨hs,h0,le_of_lt h1,le_of_lt h2⟩

lemma Ready.huge (p : l.Ready s) : 100 ≤ s := by
  by_contra! bad
  linarith [mul_le_mul_of_nonneg_left bad.le l.hθ.le,p.long,l.θ_small,l.η1]

lemma Ready.small (p : l.Ready s) : W s ≤ 1/1000 := by linarith [p.tiny,l.η1]

lemma Ready.very_small (p : l.Ready s) : W s ≤ l.c/1000 := by
  linarith [mul_le_mul_of_nonneg_left l.M1 (Wpos s).le,p.scale]

lemma Ready.step (p : l.Ready s) (t0 : 0 ≤ t) (u0 : 0 ≤ u) (time : X s-X t=u)
    (short : W s^2*u ≤ 6) : Step s t u l.θ := by
  have w := Wpos s
  refine time_step (by linarith [p.huge]) t0 l.hθ (by linarith [l.θ_small,l.η1])
    (by linarith [p.long]) u0 ?_ time
  apply le_of_mul_le_mul_left _ (pow_pos w 3)
  have a := congrArg (fun z => z*l.θ) (WWWX s)
  linarith only [a,p.long,mul_le_mul_of_nonneg_left short w.le,p.small]

lemma Ready.room (p : l.Ready s) : 6 ≤ W s^2*(X s/2) := by
  have w := Wpos s
  apply le_of_mul_le_mul_left _ w
  linarith only [p.huge,p.small,WWWX s]

lemma Ready.width (_p : l.Ready s) : l.k * W s^3 * U s ≤ 1 := by
  have b : s * W s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp s) (Wpos s).le
    linarith only [h,Wpos s,Wcancel s]
  have := mul_le_mul_of_nonneg_left b l.hk.le
  rw [show l.k * W s^3 * U s = l.k*(s*W s) by
    conv => rhs; arg 2; lhs; rw [← WWU s]
    ring]
  linarith [l.k_small,l.c_small]

lemma Ready.half (p : l.Ready s) (small : l.k * W s^3 * q ≤ 8) : q ≤ X s/2 := by
  have k := l.hk
  have w := Wpos s
  apply le_of_mul_le_mul_left _ (show 0 < l.k*W s^3 by positivity)
  linarith only [small,p.far,congrArg (fun z => l.k*z) (WWWX s)]

lemma Ready.center (p : l.Ready s) (small : q ≤ U s) : q ≤ X s/2 := by
  apply p.half
  have k := l.hk
  have w := Wpos s
  exact (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ l.k*W s^3)).trans
    (p.width.trans (by norm_num))

end Upper

end Crest
