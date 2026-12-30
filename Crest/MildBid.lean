module
public import Crest.Mild

/-! The unit-difference bid near the start of the quadratic segment. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma mild_bid (p : l.Ready s) (h : U s ≤ q) (z : l.G s (q-U s) ≤ 2*l.c*W s) :
    l.Bid s q := by
  have r := sub_nonneg.mpr h
  have b0 := l.slope_pos s r
  have lo := l.slope_low s r
  have j : 2*l.G s (q-U s) ≤ 1 := by linarith [l.mild_slope z,p.small]
  obtain ⟨v,v0,g,f⟩ := round_down b0 j
  have v1 : 0 ≤ (v:ℝ) := by positivity
  have u0 : 0 ≤ (v:ℝ)+1 := by positivity
  have a := length_limit p lo u0 (g.trans (by linarith [l.M1]))
  have uq := enough_width p h a
  have sh : W s^2*((v:ℝ)+1) ≤ 6 := by linarith
  apply unit_bid v0 uq sh
  · rw [outward p h v1]
    linarith only [l.extra_room lo v1 g l.M1]
  intro t o
  have y := mild_change p o sh h uq z
  have i := mild_slack p b0 z u0 (by linarith only [f])
  have k := l.mild_cost lo u0 g
  have c : 0 ≤ W s^2*((v:ℝ)+1) := by positivity
  linarith only [y,i,k,c,mul_le_mul_of_nonneg_right l.a0 c]
end Upper

end Crest
