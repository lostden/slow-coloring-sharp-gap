module
public import Crest.Scale

/-! Relative changes over a short move. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h l j η ε : ℝ}

noncomputable def part (s t : ℝ) := 1 - exp (t-s)

lemma gap_factors (s t : ℝ) :
    W s * (P s-P t) = s-t*(1-part s t) ∧
    W s^2 * (U s-U t) = s-t*(1-part s t)^2 ∧
    3 * W s^3 * (X s-X t) = s-t*(1-part s t)^3 := by
  have e : W s * exp t = 1-part s t := by
    rw [W,← exp_add,show -s+t=t-s by ring,part]
    ring
  rw [mul_sub (W s),WP,mul_sub (W s^2),WWU,mul_sub (3 * W s^3),WWWX]
  unfold P U X
  rw [← e]
  constructor
  · ring
  constructor <;> ring

lemma fraction (t0 : 0 ≤ t) (h : t ≤ s) :
    0 ≤ part s t ∧ part s t ≤ 1 ∧ s * part s t ≤ 3 * W s ^ 3 * (X s-X t) := by
  let p := part s t
  have p0 : 0 ≤ p := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have p1 : p ≤ 1 := sub_le_self _ (exp_pos _).le
  refine ⟨p0,p1,?_⟩
  rw [(gap_factors s t).2.2]
  change s*p ≤ s-t*(1-p)^3
  have u : (1-p)^3 ≤ 1-p := by
    have := mul_nonneg (mul_nonneg p0 (sub_nonneg.mpr p1)) (show 0 ≤ 2-p by linarith)
    linarith
  linarith [mul_le_mul_of_nonneg_left u t0,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr p1)]

lemma time_frac (h : t ≤ s) (p1 : part s t ≤ 1/2) : s-t ≤ 2 * part s t := by
  have a : (s-t+1) * (1-part s t) ≤ 1 := by
    rw [part, sub_sub_cancel]
    have z := mul_le_mul_of_nonneg_right (add_one_le_exp (s-t)) (exp_pos (t-s)).le
    rwa [← exp_add, show s-t+(t-s)=0 by ring, exp_zero] at z
  nlinarith

lemma W_frac (s t : ℝ) : W t * (1-part s t) = W s := by
  rw [W, W, part, sub_sub_cancel,← exp_add]
  congr 1
  ring

lemma normalized (h : t ≤ s) (t0 : 0 ≤ t) (hp : 0 ≤ p)
    (small : p ≤ η/100) (η1 : η ≤ 1) (big : 100 ≤ η*s) (time : s-t ≤ 2*p) :
    let A := s-t*(1-p)^3
    let B := s-t*(1-p)
    let C := s-t*(1-p)^2
    A ≤ 3*B ∧ 2*A ≤ 3*C ∧ 3*B ≤ (1+η)*A ∧ 3*C ≤ (2+η)*A := by
  have η0 : 0 ≤ η := by linarith
  have s0 := t0.trans h
  have p1 : p ≤ 1 := by linarith
  have ub : 2*(s-t)+3*t*p^2 ≤ η*(s-t*(1-p)^3) := by
    have low : s*p ≤ s-t*(1-p)^3 := by
      have h1 := mul_nonneg (mul_nonneg (mul_nonneg t0 hp) (sub_nonneg.mpr p1))
        (show 0 ≤ 2-p by linarith)
      linarith only [h1,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr p1)]
    have h2 := mul_le_mul_of_nonneg_right small (mul_nonneg s0 hp)
    have h3 := mul_le_mul_of_nonneg_right h (sq_nonneg p)
    have h4 := mul_le_mul_of_nonneg_right big hp
    linarith only [h2,h3,h4,time,mul_le_mul_of_nonneg_left low η0,hp]
  have v := mul_nonneg t0 (pow_nonneg hp 3)
  have v1 := mul_nonneg (mul_nonneg t0 (sq_nonneg p)) (sub_nonneg.mpr p1)
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ub,h,v,v1]

end Crest
