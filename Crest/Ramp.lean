module
public import Crest.Room

/-! Matching the quadratic continuation to the exponential. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma E_mono (l : Upper) (s : ℝ) (h : q ≤ r) : l.E s q ≤ l.E s r := by
  have c := l.hc
  unfold E
  gcongr

lemma E_add (l : Upper) (s q v : ℝ) :
    l.E s (q+v) = l.E s q * exp (W s^2*v) := by
  rw [E,E,mul_add,exp_add,← mul_assoc]

lemma E_peak (l : Upper) (s : ℝ) : l.E s (U s) = l.c*exp s := by rw [E,WWU]

lemma core (l : Upper) (h : q ≤ U s) : l.profile s q = max l.H (l.E s q) := ite_eq_left h

lemma apex (l : Upper) (h : 4 ≤ s) : l.H ≤ l.c * exp s :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) l.hc.le

lemma ramp (l : Upper) (hs : 4 ≤ s) (h : U s ≤ q) :
    l.profile s q = l.R s (q-U s) := by
  rcases h.eq_or_lt with e | e
  · rw [← e,l.core le_rfl,l.E_peak,max_eq_right (l.apex hs),sub_self]
    simp [R]
  exact ite_eq_right e.not_ge

lemma ramp_below (l : Upper) (s : ℝ) (r0 : 0 ≤ r) : l.R s r ≤ l.E s (U s+r) := by
  rw [l.E_add,l.E_peak]
  have c := l.hc
  have ws := Wpos s
  have v := mul_le_mul_of_nonneg_left (pos_quad (u := W s^2*r) (by positivity))
    (show 0 ≤ l.c*exp s by positivity)
  have a := congrArg (fun z => l.c * W s * r * z) (Wcancel s)
  have b := congrArg (fun z => l.c * W s^3 * r^2 * z) (Wcancel s)
  have h := mul_le_mul_of_nonneg_right (show l.k ≤ l.c/4 by linarith [l.k_small])
    (show 0 ≤ W s^3*r^2 by positivity)
  unfold R
  linarith only [v,a,b,h]

lemma major (l : Upper) (s q : ℝ) : l.profile s q ≤ max l.H (l.E s q) := by
  by_cases h : q ≤ U s
  · exact (l.core h).le
  have a := l.ramp_below s (sub_nonneg.mpr (le_of_not_ge h))
  rw [show U s+(q-U s)=q by ring] at a
  rw [profile, ite_eq_right h]
  exact a.trans (le_max_right _ _)

lemma plateau (l : Upper) (hs : 4 ≤ s) (h : W s^2*q ≤ 4) : l.profile s q = l.H := by
  have w := Wpos s
  have r : q ≤ U s := le_of_mul_le_mul_left (by rw [WWU]; exact h.trans hs) (pow_pos w 2)
  rw [l.core r]
  apply max_eq_left
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) l.hc.le

lemma at_zero (l : Upper) (s : ℝ) (s0 : 0 ≤ s) : l.profile s 0 = l.H := by
  rw [l.core (Unn s0)]
  apply max_eq_left
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show W s^2 * 0 ≤ 4 by norm_num)) l.hc.le

lemma R_inc (l : Upper) (s r v : ℝ) :
    l.R s (r+v) = l.R s r + l.G s r*v + l.k*W s^3*v^2 := by
  unfold R G
  ring

end Upper

end Crest
