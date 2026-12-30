module
public import Crest.Jumps
public import Crest.Constant

/-! The deficit is the exact counting function for unique maximizing splits. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

noncomputable def uniqueOrders (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter Isolated

theorem count_unique (N : ℕ) :
    ((uniqueOrders N).card:ℝ) = D N N := by
  classical
  unfold uniqueOrders
  rw [← sum_boole]
  induction N with
  | zero => simp [D]
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases h : Isolated n
    · rw [ite_eq_left h]
      exact le_antisymm (jump ((isolated_iff n).mp h)) (D_one_step _)
    rw [ite_eq_right h,add_zero]
    exact le_antisymm (diag_mono (by omega)) (le_of_not_gt (mt (isolated_iff n).mpr h))

theorem count_identity (N : ℕ) :
    (uniqueOrders N).card + score N N = 4*N := by
  have e := count_unique N
  rw [D_value] at e
  exact_mod_cast (show ((uniqueOrders N).card:ℝ)+score N N = 4*N by linarith)

theorem unique_limit :
    Tendsto (fun n : ℕ => ((uniqueOrders n).card:ℝ)^3 / (n*(Real.log n)^2))
      atTop (𝓝 (1/3 : ℝ)) := by
  apply sharp_limit.congr'
  filter_upwards with n
  rw [count_unique,D_value]
  ring

end Crest
