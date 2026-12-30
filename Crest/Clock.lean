module
public import Crest.Ceiling

/-! The parameter of a game and the common limit of the two comparisons. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h l j η ε : ℝ}

noncomputable def clock (n : ℕ) : ℝ :=
  Classical.choose (X_range (Nat.cast_nonneg (α:=ℝ) n))

lemma clock_spec (n : ℕ) : 0 ≤ clock n ∧ X (clock n) = n :=
  Classical.choose_spec (X_range (Nat.cast_nonneg (α:=ℝ) n))

lemma clock_top : Tendsto clock atTop atTop := by
  rw [tendsto_atTop]
  intro s
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (X s))] with n hn
  exact X_le (clock_spec n).1 (by rw [(clock_spec n).2]; exact hn)

lemma scale_top : Tendsto (fun n => P (clock n)) atTop atTop := by
  apply tendsto_atTop_mono _ clock_top
  intro n
  have a := (clock_spec n).1
  have b := mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr a) a
  unfold P
  simpa using b

theorem ratio_limit :
    Tendsto (fun n => D n n / P (clock n)) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨K,_,h⟩ := diagonal_lower (show (a+1)/2 < 1 by linarith)
    filter_upwards [scale_top.eventually (eventually_gt_atTop 0),
      (scale_top.const_mul_atTop (show 0 < (1-a)/2 by linarith)).eventually
        (eventually_gt_atTop K)] with n pn hn
    have d := h n _ (clock_spec n).1 (clock_spec n).2
    rw [lt_div_iff₀ pn]
    change K < (1-a)/2*P (clock n) at hn
    linarith only [d,hn]
  · intro a ha
    obtain ⟨K,_,h⟩ := diagonal_upper (show 1 < (a+1)/2 by linarith)
    filter_upwards [scale_top.eventually (eventually_gt_atTop 0),
      (scale_top.const_mul_atTop (show 0 < (a-1)/2 by linarith)).eventually
        (eventually_gt_atTop K)] with n pn hn
    have d := h n _ (clock_spec n).1 (clock_spec n).2
    rw [div_lt_iff₀ pn]
    change K < (a-1)/2*P (clock n) at hn
    linarith only [d,hn]

end Crest
