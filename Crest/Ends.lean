module
public import Crest.Bid

/-! Diagonal, feasibility and estimates outside the bidding range. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma L_nn (l : Upper) (s0 : 0 ≤ s) (q : ℝ) : 0 ≤ l.L s q := by
  have m : 0 ≤ l.amp := by linarith [l.a0]
  refine add_nonneg (mul_nonneg m (Pnn s0)) ?_
  by_cases h : q ≤ U s
  · rw [l.core h]
    exact l.H_pos.le.trans (le_max_left _ _)
  rw [profile,ite_eq_right h]
  have z := sub_nonneg.mpr (le_of_not_ge h)
  have c := l.hc
  have w := Wpos s
  have k := l.hk
  unfold R
  positivity

lemma overshoot (p : l.Ready s) (h : 8 ≤ l.k*W s^3*q) : l.H+q ≤ l.profile s q := by
  have w := Wpos s
  have k := l.hk
  have c := l.hc
  have z : 2*U s ≤ q := by
    apply le_of_mul_le_mul_left _ (show 0 < l.k*W s^3 by positivity)
    linarith only [h,p.width]
  have d : U s ≤ q := by linarith [Unn (by linarith [p.huge] : 0 ≤ s)]
  have a : 4 ≤ s := by linarith [p.huge]
  have g : 2 ≤ l.k*W s^3*(q-U s) := by linarith only [p.width,h]
  have b := mul_le_mul_of_nonneg_right g (sub_nonneg.mpr d)
  have j := mul_nonneg (mul_pos c w).le (sub_nonneg.mpr d)
  rw [l.ramp a d,R]
  linarith only [z,b,j,l.apex a]

lemma enough (p : l.Ready s) (small : l.k*W s^3*q ≤ 8)
    (short : W s^2*u ≤ 6) : u+q ≤ X s := by
  have b := le_of_mul_le_mul_left (short.trans p.room) (pow_pos (Wpos s) 2)
  linarith only [b,p.half small]

lemma diagonal_step (p : l.Ready s) : l.L s 1 = l.L s 0 := by
  have g : W s^2*1 ≤ 4 := by nlinarith [p.small,Wpos s]
  rw [L,L,l.plateau (by linarith [p.huge]) g,l.at_zero s (by linarith [p.huge])]
end Upper

end Crest
