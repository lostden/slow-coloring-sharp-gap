module
public import Crest.MildBid
public import Crest.Steep

/-! Combining the bids in all regions with enough vertices on the shorter side. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma steep_bid (p : l.Ready s) (h : U s ≤ q) (z : 2*l.c*W s ≤ l.G s (q-U s))
    (ub : l.G s (q-U s) ≤ 20) : l.Bid s q := by
  have b0 := l.slope_pos s (sub_nonneg.mpr h)
  have cw := l.slope_low s (sub_nonneg.mpr h)
  obtain ⟨v,v0,m,n⟩ := round_down b0 (show 2*l.G s (q-U s) ≤ l.M by linarith [l.big])
  have a : 0 ≤ (v:ℝ) := by positivity
  have u0 : 0 ≤ (v:ℝ)+l.M := by positivity
  have hi : l.G s (q-U s)*((v:ℝ)+l.M) ≤ l.M*(1+l.G s (q-U s)) := by linarith
  have ub1 : l.G s (q-U s)*((v:ℝ)+l.M) ≤ 21*l.M := by
    linarith only [hi,mul_le_mul_of_nonneg_left ub (show 0 ≤ (l.M:ℝ) by positivity)]
  have sh := length_limit p cw u0 ub1
  have uq := enough_width p h sh
  refine ⟨v+l.M,v,v0,by omega,by push_cast; exact uq,by push_cast; linarith,?_,?_⟩
  · unfold L
    rw [outward p h a]
    push_cast
    linarith only [l.extra_room cw a m le_rfl]
  intro t o
  push_cast at o ⊢
  have g := steep_change p o h z ub (by linarith only [n]) hi
  unfold L
  linarith only [g,main_gain l o]

theorem find_bid (p : l.Ready s) (q1 : 1 ≤ q) (small : l.k*W s^3*q ≤ 8) : l.Bid s q := by
  rcases le_total q (U s) with h | h
  · exact central_bid p h q1
  rcases le_total (l.G s (q-U s)) (2*l.c*W s) with b | b
  · exact mild_bid p h b
  exact steep_bid p h b (l.slope_high (by linarith [p.huge]) small)
end Upper

end Crest
