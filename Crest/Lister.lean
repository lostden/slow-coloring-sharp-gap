module
public import Crest.Taylor
public import Crest.Step

/-! Parameters and the comparison function for Lister. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

/-- The mark difference away from the transition is a fixed integer M. -/
structure Upper where
  η : ℝ
  c : ℝ
  k : ℝ
  θ : ℝ
  M : ℕ
  hη : 0 < η
  η1 : η ≤ 1/10000
  hc : 0 < c
  c1 : c ≤ η/1000
  hk : 0 < k
  k1 : 1000*k*M^2 ≤ c^3
  hθ : 0 < θ
  θ1 : θ ≤ η*k/1000
  big : 100 ≤ (M:ℝ)
  many : 2 ≤ η*M

namespace Upper

variable (l : Upper)

def amp : ℝ := 1+100*l.η

noncomputable def H : ℝ := l.c * exp 4
noncomputable def E (s q : ℝ) := l.c * exp (W s^2*q)
noncomputable def R (s r : ℝ) :=
  l.c * exp s + l.c * W s*r + l.k*W s^3*r^2
noncomputable def G (s r : ℝ) := l.c*W s+2*l.k*W s^3*r
noncomputable def profile (s q : ℝ) :=
  if q ≤ U s then max l.H (l.E s q) else l.R s (q-U s)
noncomputable def L (s q : ℝ) := l.amp*P s+l.profile s q

lemma a0 : 1 ≤ l.amp := by unfold amp; linarith [l.hη]
lemma c_small : l.c ≤ 1/1000000 := by linarith [l.η1,l.c1]

lemma M1 : (1:ℝ) ≤ l.M := by linarith [l.big]

lemma k_small : 1000*l.k ≤ l.c := by
  have c := l.hc
  have k := l.hk
  have m1 : 1 ≤ (l.M:ℝ)^2 := one_le_pow₀ l.M1
  have c1 : l.c^2 ≤ 1 := by nlinarith [l.c_small]
  linarith only [l.k1,mul_le_mul_of_nonneg_left m1 k.le,mul_le_mul_of_nonneg_left c1 c.le]

lemma k_tiny : 1000*l.k*l.M ≤ l.c^2 := by
  have m1 := mul_le_mul_of_nonneg_left (show (l.M:ℝ) ≤ (l.M:ℝ)^2 by nlinarith [l.M1]) l.hk.le
  have c := mul_le_mul_of_nonneg_right (show l.c ≤ 1 by linarith [l.c_small]) (sq_nonneg l.c)
  linarith only [l.k1,c,m1]

lemma θ_small : l.θ ≤ l.η := by
  have j : l.k ≤ 1 := by linarith [l.k_small,l.c_small]
  linarith [l.θ1,mul_le_mul_of_nonneg_left j l.hη.le,l.hη]

lemma exp4 : exp 4 ≤ 256 := by
  have h : exp (1/2) ≤ 2 := by linarith [exp_short (u:=1/2) (by norm_num) (by norm_num)]
  have z := pow_le_pow_left₀ (exp_pos _).le h 8
  rw [← exp_nat_mul] at z
  norm_num at z
  exact z

lemma H_small : l.H ≤ 1/2000 := by
  unfold H
  linarith only [mul_le_mul_of_nonneg_left exp4 l.hc.le,l.c_small]

lemma H_pos : 0 < l.H := mul_pos l.hc (exp_pos _)
lemma E_pos (s q : ℝ) : 0 < l.E s q := mul_pos l.hc (exp_pos _)

lemma make (η0 : 0 < η) (η1 : η ≤ 1/10000) : ∃ l : Upper, l.η = η := by
  obtain ⟨M,h⟩ := exists_nat_gt (100+2/η)
  have g := div_pos (by norm_num : (0:ℝ) < 2) η0
  have m : 0 < (M:ℝ) := by linarith
  let c := η/1000
  let k := c^3/(1000*(M:ℝ)^2)
  have hc : 0 < c := by unfold c; positivity
  have hk : 0 < k := by unfold k; positivity
  refine ⟨⟨η,c,k,η*k/1000,M,η0,η1,hc,le_rfl,hk,?_,by positivity,le_rfl,
    by linarith,?_⟩,rfl⟩
  · unfold k
    field_simp
    exact le_rfl
  · have := (div_lt_iff₀ η0).mp (show 2/η < (M:ℝ) by linarith)
    linarith

end Upper

end Crest
