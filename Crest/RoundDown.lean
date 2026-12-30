module
public import Crest.LogBid
public import Crest.Splice

/-! Leaving one extra unit of room before taking the floor. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma round_down (b0 : 0 < b) (h : 2*b ≤ e) :
    ∃ v : ℕ, 0 < v ∧ b*((v:ℝ)+1) ≤ e ∧ e ≤ b*((v:ℝ)+2) := by
  obtain ⟨v,z,a,c⟩ := cut_step b0 (show b ≤ e-b by linarith)
  exact ⟨v,z,by linarith,by linarith⟩

lemma extra_room (l : Upper) (lo : l.c*W s ≤ b) (v0 : 0 ≤ v)
    (cost : b*(v+1) ≤ e) (small : e ≤ l.M) : b*v+l.k*W s^3*v^2 ≤ e := by
  have w := Wpos s
  have c := l.hc
  have k := l.hk
  have j : 0 < b := (mul_pos c w).trans_le lo
  have a := pow_le_pow_left₀ (mul_nonneg j.le v0) (show b*v ≤ l.M by linarith) 2
  have f := pow_le_pow_left₀ (mul_pos c w).le lo 3
  have g := mul_le_mul_of_nonneg_left a (show 0 ≤ l.k*W s^3 by positivity)
  have d := mul_le_mul_of_nonneg_right l.k1 (pow_pos w 3).le
  have y : l.k*W s^3*v^2 ≤ b := by
    apply le_of_mul_le_mul_left _ (pow_pos j 2)
    linarith only [g,d,f,pow_pos j 3]
  linarith only [cost,y]

lemma length_limit (p : l.Ready s) (lo : l.c*W s ≤ b) (u0 : 0 ≤ u)
    (cost : b*u ≤ 21*l.M) : W s^2*u ≤ 1 := by
  have w := Wpos s
  have c := l.hc
  apply le_of_mul_le_mul_left _ c
  have j := (mul_le_mul_of_nonneg_right lo u0).trans cost
  linarith only [mul_le_mul_of_nonneg_left j w.le,p.scale,c]

lemma enough_width (p : l.Ready s) (h : U s ≤ q) (cost : W s^2*u ≤ 1) :
    u ≤ q := by
  apply le_of_mul_le_mul_left _ (pow_pos (Wpos s) 2)
  linarith only [cost,mul_le_mul_of_nonneg_left h (sq_nonneg (W s)),WWU s,p.huge]
end Upper

end Crest
