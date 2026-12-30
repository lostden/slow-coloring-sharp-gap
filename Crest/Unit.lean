module
public import Crest.Rounding

/-! A unit mark difference suffices throughout the exponential region. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma unit_bid {v : ℕ} (v0 : 0 < v)
    (ub : (v:ℝ)+1 ≤ q) (sh : W s^2*((v:ℝ)+1) ≤ 6)
    (out : l.profile s (q+v) ≤ l.profile s q + 1)
    (inn : ∀ t, Step s t ((v:ℝ)+1) l.θ →
      l.profile t (q-((v:ℝ)+1)) + 1 ≤ l.profile s q + l.amp*W s^2*((v:ℝ)+1)) :
    l.Bid s q := by
  refine ⟨v+1,v,v0,by omega,by push_cast; exact ub,by push_cast; exact sh,?_,?_⟩
  · unfold L
    push_cast
    linarith
  · intro t a
    unfold L
    push_cast at *
    linarith only [main_gain l a,inn t a]

lemma short_bid (p : l.Ready s) (h : q ≤ U s) (b : 2 ≤ W s^2*q)
    (small : l.E s q ≤ 1/16) : l.Bid s q := by
  have w := Wpos s
  obtain ⟨v,v0,lb,ub,sz⟩ := cover_step (pow_pos w 2) (by nlinarith [p.small])
  have g := le_of_mul_le_mul_left (sz.trans b) (pow_pos w 2)
  have sh : W s^2*((v:ℝ)+1) ≤ 6 := by linarith
  apply unit_bid v0 g sh
  · apply (l.major _ _).trans
    rw [l.core h,l.E_add]
    have j := exp_monotone ub
    have m := mul_le_mul small (j.trans exp_three_halves) (exp_pos _).le (by norm_num)
    exact max_le (by linarith [le_max_left l.H (l.E s q)])
      (by linarith [le_max_right l.H (l.E s q),l.E_pos s q])
  · intro t a
    have r : q-((v:ℝ)+1) ≤ U s := by linarith [show 0 ≤ (v:ℝ) by positivity]
    obtain ⟨_,e,_,j⟩ := p.drift a sh (sub_nonneg.mpr g) r
    have l1 : l.E t (q-((v:ℝ)+1)) ≤ l.E s q :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [e,j])) l.hc.le
    have c : l.profile t (q-((v:ℝ)+1)) ≤ l.profile s q := by
      rw [l.core h]
      exact (l.major _ _).trans (max_le_max le_rfl l1)
    have d : 1 ≤ W s^2*((v:ℝ)+1) := by linarith [sq_nonneg (W s)]
    linarith only [c,d,mul_le_mul_of_nonneg_right l.a0 (show 0 ≤ W s^2*((v:ℝ)+1) by linarith)]
end Upper

end Crest
