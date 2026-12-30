module
public import Crest.Bend

/-! Payment for an inward move in the exponential region. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Lower
variable {l : Lower}

lemma Ready.back (R : l.Ready s) (A : Step s t u l.η) (h : q ≤ U s) :
    l.a * P t + l.E s q * exp (-(l.b*W s^2*u)) ≤ l.L t (max (q-u) 0) := by
  let r := max (q-u) 0
  have r0 : 0 ≤ r := le_max_right _ _
  have hr : r ≤ U t := by
    have slow : (2+l.η)*W s ≤ 1 := by nlinarith [l.hη1,R.slow,Wpos s]
    have d := A.widthHi.trans (mul_le_mul_of_nonneg_right slow A.positive)
    exact max_le (by linarith) (Unn A.older)
  rw [l.L_in hr,← mul_neg,← l.E_add s q (-u)]
  apply add_le_add_right
  apply le_trans (l.E_mono s (show q + -u ≤ r by rw [← sub_eq_add_neg]; exact le_max_left _ _))
  have c0 : 0 ≤ l.c := by linarith [l.hc]
  have b := l.hb
  have w := Wpos s
  have w1 := Wanti A.order
  unfold E
  gcongr

lemma Ready.inner_drop (R : l.Ready s) (A : Step s t u l.η)
    (q0 : 0 ≤ q) (h : q ≤ U s) (v0 : 0 ≤ v) (e1 : 1 ≤ u-v)
    (p : l.L s (q+v)-l.L s q ≤ u-v) :
    l.L s q ≤ l.L t (max (q-u) 0) + (u-v) := by
  have c0 := l.hc
  have y := l.E_low s q0
  have b := l.hb
  have w := Wpos s
  have k1 := c0.trans y
  have bound : l.b*W s^2*l.E s q^2 ≤ l.η := by
    have e := mul_le_mul_of_nonneg_left (l.E_le h) w.le
    have a := pow_le_pow_left₀ (show 0 ≤ W s*l.E s q from mul_nonneg w.le (by linarith))
      (e.trans R.ceiling) 2
    have h1 := mul_le_mul_of_nonneg_right l.hb1.le (sq_nonneg (W s*l.E s q))
    linarith only [h1,a,mul_le_mul_of_nonneg_left l.hη1 l.hη.le,l.hη]
  have z := R.paid h v0 e1 p k1
  rw [show v+(u-v)=u by ring] at z
  have bud := central_budget l.hη l.hη1 k1
    (l.enough.trans (mul_le_mul_of_nonneg_left y l.hη.le))
    (show 0 ≤ l.b*W s^2 by positivity) bound (show 0 ≤ u-v by linarith)
    (u:=u) (by rw [show u-(u-v)=v by ring]; exact R.charge h v0 p)
  have f := mul_le_mul_of_nonneg_right l.fit
    (mul_nonneg (sq_nonneg (W s)) A.positive)
  rw [l.L_in h]
  linarith only [z,bud,f,R.back A h,mul_le_mul_of_nonneg_left A.hi l.ha.le]

end Lower

end Crest
