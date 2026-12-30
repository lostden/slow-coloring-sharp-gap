module
public import Crest.Scale

/-! Elementary exponential inequalities used by both strategies. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h l j η ε : ℝ}

lemma pos_quad (u0 : 0 ≤ u) : 1+u+u^2/4 ≤ exp u := by
  have h := add_one_le_exp (u/2)
  have z := pow_le_pow_left₀ (show 0 ≤ u/2 + 1 by positivity) h 2
  rw [sq (exp _),← exp_add,show u/2+u/2=u by ring] at z
  linarith

lemma neg_quad (u0 : 0 ≤ u) : exp (-u) ≤ 1-u+3*u^2/4 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have b : 0 ≤ 1-u+3*u^2/4 := by nlinarith [sq_nonneg (u-1)]
  have z := mul_le_mul_of_nonneg_right (pos_quad u0) b
  linarith only [z,pow_nonneg u0 3,pow_nonneg u0 4]

lemma exp_short (u0 : 0 ≤ u) (u1 : u ≤ 1/2) : exp u ≤ 1+2*u := by
  apply (exp_bound_div_one_sub_of_interval u0 (by linarith)).trans
  rw [div_le_iff₀ (by linarith : 0 < 1-u)]
  nlinarith

lemma exp_loss (s t : ℝ) : exp s-exp t ≤ (s-t)*exp s := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (t-s)) (exp_pos s).le
  rw [← exp_add,show t-s+s=t by ring] at h
  linarith

lemma exp_grow (s t : ℝ) : (t-s)*exp s ≤ exp t-exp s := by
  linarith only [exp_loss s t]

lemma discrete_loss (K1 : 1 ≤ K) (e1 : 1 ≤ e) (r0 : 0 ≤ r)
    (pay : K*(exp t-1)+r ≤ e) :
    K * (1-exp (-t)) + r/4 ≤ e - e/(K+1) := by
  have k0 : 0 < K := by linarith
  have a : K*(1-exp (-t))*(K+1)^2 ≤ K^2*(K*(exp t-1))+K := by
    rw [exp_neg]
    apply le_of_mul_le_mul_left _ (exp_pos t)
    field_simp
    linarith only [sq_nonneg (K*(exp t-1)-1)]
  have b := mul_le_mul_of_nonneg_left pay (sq_nonneg K)
  have c := mul_le_mul_of_nonneg_right (show (K+1)^2 ≤ 4*K^2 by nlinarith) r0
  have d := mul_le_mul_of_nonneg_left e1 k0.le
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < K+1 by positivity) 2)
  rw [sub_mul, show e/(K+1)*(K+1)^2=e*(K+1) by field_simp]
  linarith only [a,b,c,d]


lemma central_budget (η0 : 0 < η) (η1 : η ≤ 1/100)
    (K1 : 1 ≤ K) (big : 1 ≤ η*K)
    (d0 : 0 ≤ d) (small : d*K^2 ≤ η)
    (e0 : 0 ≤ e) (cap : K*d*(u-e) ≤ e) :
    (1-10*η)*d*u + K*d*e ≤ e/(K+1) := by
  have k0 : 0 < K := by linarith
  have k1 : d*K ≤ η := le_trans (mul_le_mul_of_nonneg_left (show K ≤ K^2 by nlinarith) d0) small
  have left : K*d*u ≤ (1+η)*e := by
    linarith only [cap,mul_le_mul_of_nonneg_right k1 e0]
  have h1 := mul_le_mul_of_nonneg_left left (show 0 ≤ 1-10*η by linarith)
  have h2 := mul_le_mul_of_nonneg_right small e0
  have h3 := mul_le_mul_of_nonneg_right big e0
  apply le_of_mul_le_mul_left _ k0
  apply le_trans (b:=(1-η)*e)
  · linarith only [h1,h2,mul_nonneg η0.le e0,mul_nonneg (sq_nonneg η) e0]
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < K+1)]
    linarith only [h3,mul_nonneg η0.le e0]

end Crest
