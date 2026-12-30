module
public import Crest.Guards

/-! The linear continuation supplies a reply when the imbalance is large. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Lower
variable {l : Lower}

lemma top_mono (l : Lower) (h : t ≤ s) : l.top t ≤ l.top s := by
  have c0 : 0 ≤ l.c := by linarith [l.hc]
  have b := l.hb
  unfold top
  gcongr

lemma Ready.slope (R : l.Ready s) (A : Step s t u l.η) :
    (l.b * W t^2)*l.top t ≤ W s := by
  have w := Wpos s
  have u1 := Wpos t
  have t0 := l.top_pos t
  have v1 : l.b*W t^2 ≤ 4*W s^2 := by
    have p := pow_le_pow_left₀ u1.le A.sped 2
    linarith [mul_le_mul_of_nonneg_right l.hb1.le (sq_nonneg (W t))]
  have v2 := mul_le_mul v1 (l.top_mono A.order) t0.le (by positivity)
  have v3 := mul_le_mul_of_nonneg_left (show W s*l.top s ≤ 1/4 by linarith [R.ceiling,l.hη1]) w.le
  linarith only [v2,v3]

lemma Ready.top_diff (R : l.Ready s) (A : Step s t u l.η) :
    l.top s-l.top t ≤ l.η * W s^2*u := by
  have w := Wpos s
  have u0 := A.positive
  have e := mul_le_mul_of_nonneg_left (exp_loss (l.b*s) (l.b*t))
    (show 0 ≤ l.c by linarith [l.hc])
  have e1 : l.top s-l.top t ≤ (s-t)*l.top s := by
    have e2 := mul_le_mul_of_nonneg_right l.hb1.le
      (mul_nonneg (sub_nonneg.mpr A.order) (l.top_pos s).le)
    unfold top at *
    linarith only [e,e2]
  have h := mul_le_mul_of_nonneg_right A.corner (l.top_pos s).le
  have q := mul_le_mul_of_nonneg_right (show W s*l.top s ≤ l.η/6 by linarith [R.ceiling,l.hη])
    (show 0 ≤ W s^2*u by positivity)
  linarith only [e1,h,q]

lemma Ready.support (R : l.Ready s) (A : Step s t u l.η) (q : ℝ) :
    l.a*P t+l.top t + W s*(q-U t) ≤ l.L t q := by
  rcases le_total (U t) q with h|h
  · rw [l.L_out h]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Wanti A.order) (sub_nonneg.mpr h)) _
  rw [l.L_in h]
  have c0 : 0 ≤ l.c := by linarith [l.hc]
  have e := mul_le_mul_of_nonneg_left
    (exp_loss (l.b*W t^2*U t) (l.b*W t^2*q)) c0
  have a : l.E t (U t)-l.E t q ≤ (l.b*W t^2)*l.E t (U t)*(U t-q) := by
    unfold E
    linarith only [e]
  rw [l.exp_top] at a
  linarith only [a,mul_le_mul_of_nonneg_right (R.slope A) (sub_nonneg.mpr h)]

lemma Ready.outer_drop (R : l.Ready s) (A : Step s t u l.η) (h : U s ≤ q)
    (hv : 0 ≤ v) (blocked : W s*v ≤ u-v) : l.L s q ≤ l.L t (q-u)+(u-v) := by
  have w := Wpos s
  have u0 := A.positive
  have rate : l.a * (1+l.η) + l.η ≤ 1 := by
    nlinarith [l.fit,l.hb1,l.hη,l.hη1]
  have z := mul_le_mul_of_nonneg_right rate (show 0 ≤ W s^2 * u by positivity)
  have d : W s*u-W s^2*u ≤ u-v := by
    have h1 := mul_le_mul_of_nonneg_left blocked (sub_nonneg.mpr (show W s ≤ 1 by linarith [R.slow]))
    have h2 := mul_le_mul_of_nonneg_left (show 0 ≤ u-v from (mul_nonneg w.le hv).trans blocked) (sq_nonneg (W s))
    linarith only [h1,h2]
  rw [l.L_out h]
  linarith only [R.support A (q-u),mul_le_mul_of_nonneg_left A.hi l.ha.le,z,
    mul_le_mul_of_nonneg_left A.widthLo w.le,R.top_diff A,d]

end Lower

end Crest
