module
public import Crest.Terraces
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A common parametrization for the width of the central region and the main term in the deficit. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h l j η ε : ℝ}
noncomputable section

/-- The parameter is chosen so the reference score, width and slope are elementary. -/
def X (s : ℝ) := s * exp s ^ 3 / 3
def P (s : ℝ) := s * exp s
def U (s : ℝ) := s * exp s ^ 2
def W (s : ℝ) := exp (-s)

lemma Wpos (s : ℝ) : 0 < W s := exp_pos _

lemma Pnn (h : 0 ≤ s) : 0 ≤ P s := mul_nonneg h (exp_pos _).le
lemma Unn (h : 0 ≤ s) : 0 ≤ U s := mul_nonneg h (sq_nonneg _)
lemma Xnn (h : 0 ≤ s) : 0 ≤ X s := by unfold X; positivity

lemma Wanti (h : t ≤ s) : W s ≤ W t := exp_le_exp.mpr (by linarith)

lemma Wcancel (s : ℝ) : W s * exp s = 1 := by
  rw [W,← exp_add,neg_add_cancel,exp_zero]

lemma WU (s : ℝ) : W s * U s = P s := by
  unfold U P
  linear_combination s * exp s * Wcancel s

lemma WP (s : ℝ) : W s * P s = s := by
  unfold P
  linear_combination s * Wcancel s

lemma WX (s : ℝ) : 3 * W s * X s = U s := by
  unfold X U
  linear_combination s * exp s ^ 2 * Wcancel s

lemma WWX (s : ℝ) : 3 * W s ^ 2 * X s = P s := by
  rw [← WU,← WX]; ring

lemma WWWX (s : ℝ) : 3 * W s ^ 3 * X s = s := by
  linear_combination W s * WWX s + WP s

lemma WWU (s : ℝ) : W s ^ 2 * U s = s := by
  rw [sq,mul_assoc,WU,WP]

lemma X_incr (t0 : 0 ≤ t) (e : t < s) : X t < X s := by
  unfold X
  have := exp_pos t
  apply (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<3)).mpr
  exact (mul_lt_mul_of_pos_right e (by positivity : 0 < exp t ^ 3)).trans_le
    (mul_le_mul_of_nonneg_left (by gcongr) (t0.trans e.le))

lemma X_le (s0 : 0 ≤ s) (e : X t ≤ X s) : t ≤ s :=
  le_of_not_gt fun a => (X_incr s0 a).not_ge e

lemma P_mono (t0 : 0 ≤ t) (e : t ≤ s) : P t ≤ P s := by
  unfold P
  exact mul_le_mul e (exp_le_exp.mpr e) (exp_pos _).le (t0.trans e)

lemma X_range (a0 : 0 ≤ a) : ∃ s, 0 ≤ s ∧ X s = a := by
  have h : Continuous X := (continuous_id.mul (continuous_exp.pow 3)).div_const _
  have h0 : X 0 ≤ a := by simpa [X] using a0
  have ha : a ≤ X (3*a) := by
    have h1 : (1:ℝ) ≤ exp (3*a)^3 :=
      one_le_pow₀ (Real.one_le_exp_iff.mpr (by positivity))
    unfold X
    nlinarith
  obtain ⟨s,p,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 3*a by positivity)
    h.continuousOn (show a ∈ Set.Icc (X 0) (X (3*a)) from ⟨h0,ha⟩)
  exact ⟨s,p.1,e⟩

end

end Crest
