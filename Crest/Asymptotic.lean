module
public import Crest.Clock

/-! Conversion between the internal scale and the natural logarithm. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h l j η ε : ℝ}

lemma log_scale : Tendsto (fun s : ℝ => Real.log s / s) atTop (𝓝 0) := by
  have f : Tendsto (fun s : ℝ => 4/Real.log s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds f ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with s h
    exact div_nonneg (Real.log_nonneg h) (by linarith)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s h
  have s0 : 0 < s := by linarith
  have l := Real.log_pos h
  have k := pos_quad l.le
  rw [exp_log s0] at k
  rw [div_le_div_iff₀ s0 l]
  nlinarith

lemma log_clock (h : 0 < s) : Real.log (X s) = Real.log s + 3*s - Real.log 3 := by
  have b : 0 < exp s := exp_pos s
  rw [X,Real.log_div (by positivity) (by norm_num),Real.log_mul h.ne' (by positivity),
    Real.log_pow,Real.log_exp]
  norm_num

lemma correct_scale :
    Tendsto (fun n : ℕ => Real.log (n:ℝ) / clock n) atTop (𝓝 3) := by
  have r := log_scale.comp clock_top
  have b : Tendsto (fun n => Real.log 3 / clock n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop clock_top
  have z := (r.add (tendsto_const_nhds (x:=(3:ℝ)))).sub b
  rw [zero_add,sub_zero] at z
  apply z.congr'
  filter_upwards [clock_top.eventually (eventually_gt_atTop 0)] with n hn
  change Real.log (clock n)/clock n+3-Real.log 3/clock n=Real.log (n:ℝ)/clock n
  have c := log_clock hn
  rw [(clock_spec n).2] at c
  rw [c]
  field_simp

end Crest
