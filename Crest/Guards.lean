module
public import Crest.Painter

/-! Positions outside the comparison region follow from the product estimate. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Lower
variable {l : Lower}

lemma Ready.one (R : l.Ready s) : 1 ≤ s := by
  by_contra! neg
  linarith only [mul_le_mul_of_nonneg_left neg.le l.hη.le,R.large,l.hη1]

lemma Ready.slow (R : l.Ready s) : W s ≤ 1/10 := by linarith [R.tiny,l.hη1]

lemma Ready.low_top (R : l.Ready s) : l.top s ≤ P s := by
  apply le_of_mul_le_mul_left _ (Wpos s)
  rw [WP]
  linarith [R.one,R.ceiling,l.hη1]

lemma Ready.inside (R : l.Ready s) (h : q ≤ 2 * U s) : l.L s q ≤ 3*P s := by
  have h1 := Unn (show 0 ≤ s by linarith [R.one])
  have h2 := Pnn (show 0 ≤ s by linarith [R.one])
  apply (l.L_mono s h).trans
  rw [l.L_out (by linarith : U s ≤ 2*U s)]
  have ha := mul_le_mul_of_nonneg_right (show l.a ≤ 1 by linarith [l.small_a,l.hη]) h2
  linarith only [R.low_top,WU s,ha]

lemma Ready.outside (R : l.Ready s) (h : 2*U s ≤ q) :
    4*X s*l.L s q ≤ q^2 := by
  have ss : 0 ≤ s := by linarith [R.one]
  have h1 := Unn ss
  have h2 := Pnn ss
  have x0 := Xnn ss
  have ha := mul_le_mul_of_nonneg_right (show l.a ≤ 1 by linarith [l.small_a,l.hη]) h2
  have z : l.L s q ≤ 3/2*W s*q := by
    rw [l.L_out (by linarith : U s ≤ q)]
    linarith only [ha,mul_le_mul_of_nonneg_left h (Wpos s).le,R.low_top,WU s]
  have t := mul_le_mul_of_nonneg_left z x0
  have m := mul_le_mul_of_nonneg_right h (show 0 ≤ q by linarith)
  rw [← WX] at m
  linarith only [t,m]

lemma Ready.long_side (R : l.Ready s) : 3*P s ≤ X s := by
  rw [← WWX]
  apply le_of_sub_nonneg
  have := Xnn (show 0 ≤ s by linarith [R.one])
  have := Wpos s
  linarith only [mul_nonneg (show 0 ≤ 1-9*W s^2 by nlinarith [R.slow]) (Xnn (by linarith [R.one] : 0 ≤ s))]

end Lower

end Crest
