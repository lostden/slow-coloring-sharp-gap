module
public import Crest.Asymptotic

/-! The exact leading constant in the balanced slow-coloring gap. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h l j η ε : ℝ}

lemma cube_identity (s : ℝ) : P s^3 = 3*s^2*X s := by
  unfold X P
  ring

lemma ratio_identity (x : ℕ) (h : 0 < clock x) :
    3 * (D x x/P (clock x))^3 / (Real.log x / clock x)^2 =
      (4*(x:ℝ)-score x x)^3 / (x*(Real.log x)^2) := by
  have c := cube_identity (clock x)
  rw [(clock_spec x).2] at c
  rw [D_value,show 2*((x:ℝ)+x) = 4*x by ring,div_pow,div_pow,c]
  rw [div_div_eq_mul_div]
  field_simp

theorem sharp_limit :
    Tendsto (fun n : ℕ => (4*(n:ℝ)-score n n)^3 / (n*(Real.log n)^2))
      atTop (𝓝 (1/3 : ℝ)) := by
  have z := ((ratio_limit.pow 3).const_mul 3).div (correct_scale.pow 2) (by norm_num)
  norm_num at z
  apply z.congr'
  filter_upwards [clock_top.eventually (eventually_gt_atTop 0)] with n h
  exact ratio_identity n h

end Crest
