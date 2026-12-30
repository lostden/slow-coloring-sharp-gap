module
public import Crest.Unit

/-! The exponential determines the correct logarithmic length of the next bid. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma log_step (k : 1/16 ≤ K) :
    1/(K+1) ≤ log (1+1/K) ∧ log (1+1/K) ≤ 4 ∧
    K * exp (log (1+1/K)) = K+1 ∧
    K * exp (-log (1+1/K)) = K-1+1/(K+1) ∧ 1/2000 ≤ K-1+1/(K+1) := by
  have k0 : 0 < K := by linarith
  have a : 0 < 1+1/K := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply le_trans _ (one_sub_inv_le_log_of_pos a)
    field_simp
    linarith
  · rw [log_le_iff_le_exp a]
    have u := (div_le_iff₀ k0).mpr (show 1 ≤ 16*K by linarith)
    linarith [exp_four_ge]
  · rw [exp_log a]
    field_simp
  · rw [exp_neg,exp_log a]
    field_simp
    ring
  · field_simp
    nlinarith [mul_nonneg k0.le (show 0 ≤ K-1/16 by linarith)]

lemma Ready.cutoff (p : l.Ready s) (h : q ≤ U s) (e : 1/16 ≤ l.E s q) :
    5 ≤ W s^2*q ∧ W s^2 ≤ 1/(l.E s q+1) := by
  have w := Wpos s
  constructor
  · by_contra! bad
    have j := mul_le_mul l.c_small ((exp_le_exp.mpr bad.le).trans exp_five)
      (exp_pos _).le (by norm_num)
    unfold E at e
    linarith
  · have g := l.E_pos s q
    rw [le_div_iff₀ (by positivity)]
    have z := l.E_mono s h
    rw [l.E_peak] at z
    have f := mul_le_mul_of_nonneg_left z (sq_nonneg (W s))
    have r := congrArg (fun z => l.c*W s*z) (Wcancel s)
    have j := mul_le_mul_of_nonneg_right l.c_small w.le
    have i : W s^2 ≤ 1/4 := by nlinarith [p.small]
    linarith only [r,f,j,i,p.small]
end Upper

end Crest
