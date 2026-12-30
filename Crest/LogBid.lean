module
public import Crest.LogStep

/-! A rounded logarithmic bid in the middle of the central region. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma log_bid (p : l.Ready s) (h : q ≤ U s) (e : 1/16 ≤ l.E s q) : l.Bid s q := by
  obtain ⟨a,b,c,d,f⟩ := log_step e
  have w := Wpos s
  obtain ⟨j,m⟩ := p.cutoff h e
  obtain ⟨v,v0,z,tv⟩ := cut_step (pow_pos w 2) (m.trans a)
  have sw : W s^2 ≤ 1 := by nlinarith [p.small]
  have sh : W s^2*((v:ℝ)+1) ≤ 5 := by linarith
  have g := le_of_mul_le_mul_left (sh.trans j) (pow_pos w 2)
  have sp : W s^2*((v:ℝ)+1) ≤ 6 := by linarith
  apply unit_bid v0 g sp
  · apply (l.major _ _).trans
    rw [l.E_add,l.core h]
    have y := mul_le_mul_of_nonneg_left (exp_le_exp.mpr z) (l.E_pos s q).le
    rw [c] at y
    exact max_le (by linarith [le_max_left l.H (l.E s q)])
      (by linarith [le_max_right l.H (l.E s q)])
  intro t o
  have sn : 0 ≤ W s^2*((v:ℝ)+1) := by positivity
  have l1 : l.E s (q-((v:ℝ)+1)) ≤ l.E s q - 1 + 1/(l.E s q+1) := by
    rw [sub_eq_add_neg,l.E_add,mul_neg,← d]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg tv)) (l.E_pos s q).le
  have h1 := p.approx o sp (sub_nonneg.mpr g) (by linarith [show 0 ≤ (v:ℝ) by positivity])
  have h2 := mul_le_mul_of_nonneg_right (show 1+48*l.c ≤ l.amp by
    unfold amp; linarith [l.c1,l.hη]) sn
  have h3 := mul_le_mul_of_nonneg_left sn l.hc.le
  apply (add_le_add_left (l.major t _) _).trans
  rw [l.core h]
  have l2 := le_max_right l.H (l.E s q)
  rw [← le_sub_iff_add_le]
  apply max_le <;> linarith only [l.H_small,f,l1,l2,h1,h2,h3,a,tv]

lemma central_bid (p : l.Ready s) (h : q ≤ U s) (hq : 1 ≤ q) : l.Bid s q := by
  rcases le_total (W s^2*q) 2 with a | a
  · exact close_bid p hq a
  rcases le_total (l.E s q) (1/16) with b | b
  · exact short_bid p h a b
  exact log_bid p h b
end Upper

end Crest
