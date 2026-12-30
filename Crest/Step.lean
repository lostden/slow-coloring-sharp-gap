module
public import Crest.Ratios

/-! Simultaneous two-sided estimates for the changes in the main scale and the width. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h l j η ε : ℝ}

structure Step (s t u η : ℝ) : Prop where
  older : 0 ≤ t
  order : t ≤ s
  positive : 0 ≤ u
  lo : W s ^ 2 * u ≤ P s-P t
  hi : P s-P t ≤ (1+η)*W s ^ 2 * u
  widthLo : 2*W s*u ≤ U s-U t
  widthHi : U s-U t ≤ (2+η)*W s*u
  sped : W t ≤ 2*W s
  rise : W t-W s ≤ η * W s^4 * u
  grow : (W t^2-W s^2)*U s ≤ 24*W s^3 * u
  corner : s-t ≤ 6*W s^3*u

set_option maxHeartbeats 800000 in
lemma time_step (s0 : 0 < s) (t0 : 0 ≤ t) (_η0 : 0 < η) (η1 : η ≤ 1)
    (big : 100 ≤ η*s) (u0 : 0 ≤ u) (short : u ≤ η/100 * X s)
    (time : X s-X t = u) : Step s t u η := by
  have h : t ≤ s := X_le s0.le (by linarith)
  obtain ⟨p0,p1,sp⟩ := fraction t0 h
  have w := Wpos s
  have wt := Wpos t
  rw [time] at sp
  have pp : part s t ≤ η/100 := by
    apply le_of_mul_le_mul_left _ s0
    have := mul_le_mul_of_nonneg_left short (show 0 ≤ 3*W s^3 by positivity)
    linarith only [sp,this,congrArg (fun z => (η/100)*z) (WWWX s)]
  have sm : part s t ≤ 1/2 := by linarith
  have tm := time_frac h sm
  obtain ⟨a,b,c⟩ := gap_factors s t
  rw [time] at c
  obtain ⟨r1,r2,r3,r4⟩ := normalized h t0 p0 pp η1 big tm
  rw [← a,← c] at r1 r3
  rw [← b,← c] at r2 r4
  have wt2 : W t ≤ 2*W s := by
    linarith only [W_frac s t,mul_le_mul_of_nonneg_left sm wt.le]
  have diff : W t-W s ≤ 2*W s*part s t := by
    linarith only [W_frac s t,mul_le_mul_of_nonneg_right wt2 p0]
  have slope : W t^2 - W s^2 ≤ 6*W s^2*part s t := by
    have a1 := mul_le_mul diff (show W t+W s ≤ 3*W s by linarith)
      (show 0 ≤ W t+W s by positivity) (by positivity)
    linarith only [a1]
  refine ⟨t0,h,u0,?_,?_,?_,?_,wt2,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ w
    linarith only [r1]
  · apply le_of_mul_le_mul_left _ w
    linarith only [r3]
  · apply le_of_mul_le_mul_left _ (pow_pos w 2)
    linarith only [r2]
  · apply le_of_mul_le_mul_left _ (pow_pos w 2)
    linarith only [r4]
  · apply le_of_mul_le_mul_left _ s0
    have k1 := mul_le_mul_of_nonneg_right big (show 0 ≤ W s^4 * u by positivity)
    linarith only [mul_le_mul_of_nonneg_left diff s0.le,
      mul_le_mul_of_nonneg_left sp w.le,k1,show 0 ≤ W s^4*u by positivity]
  · have z := mul_le_mul_of_nonneg_right slope (Unn s0.le)
    have l := congrArg (fun z => z * part s t) (WWU s)
    linarith only [z,l,sp,mul_nonneg s0.le p0]
  · have es : 1 ≤ s := by nlinarith
    linarith only [sp,tm,mul_le_mul_of_nonneg_right es p0]

end Crest
