module
public import Crest.Ties

/-! For any fixed distance all the intermediate splits tie with density one. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

lemma sublinear :
    Tendsto (fun n : ℕ => D n n / (n:ℝ)) atTop (𝓝 0) := by
  have e : Tendsto (fun n => W (clock n)) atTop (𝓝 0) :=
    (show Tendsto W atTop (𝓝 0) from Real.tendsto_exp_neg_atTop_nhds_zero).comp clock_top
  have f := ratio_limit.mul ((e.pow 2).const_mul 3)
  norm_num at f
  apply f.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ), scale_top.eventually (eventually_gt_atTop 0)]
    with n h z
  have g := WWX (clock n)
  rw [(clock_spec n).2] at g
  change D n n / P (clock n) * (3*W (clock n)^2) = D n n / n
  have p : 0 < (n:ℝ) := by positivity
  field_simp
  linear_combination D n n * g

theorem tie_density (B : ℕ) :
    Tendsto (fun N : ℕ => ((exceptions B N).card:ℝ) / N) atTop (𝓝 0) := by
  have g := (sublinear.comp (tendsto_add_atTop_nat (2*B))).const_mul (4*B:ℝ)
  rw [mul_zero] at g
  refine squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ g
  filter_upwards [eventually_gt_atTop (2*B)] with n h
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have p : 0 < (↑(n+2*B):ℝ) := by exact_mod_cast (show 0 < n+2*B by omega)
  change ((exceptions B n).card:ℝ) / n ≤ 4*B*(D (n+2*B) (n+2*B)/↑(n+2*B))
  rw [← mul_div_assoc,div_le_div_iff₀ h0 p]
  have b : (↑(n+2*B):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (by omega : n+2*B ≤ 2*n)
  have f := D_nn (n+2*B) (n+2*B)
  have a := mul_le_mul (exception_bound B n) b p.le (by positivity)
  linarith only [a]

end Crest
