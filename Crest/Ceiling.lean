module
public import Crest.Upper
public import Crest.Floor

/-! Every coefficient above one is valid up to a fixed additive error. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h l j η ε : ℝ}

theorem diagonal_upper (ha : 1 < a) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ x : ℕ, ∀ s, 0 ≤ s → X s = (x:ℝ) → D x x ≤ a * P s + K := by
  let δ := min ((a-1)/100) (1/10000)
  have d0 : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨l,e⟩ := Upper.make d0 (min_le_right _ _)
  obtain ⟨K,k0,b⟩ := l.upper_game
  refine ⟨K+l.H,add_nonneg k0 l.H_pos.le,?_⟩
  intro x s s0 h
  have z := b x x le_rfl s s0 h
  rw [sub_self,Upper.L,l.at_zero s s0] at z
  have d : δ ≤ (a-1)/100 := min_le_left _ _
  have hi : l.amp ≤ a := by rw [Upper.amp,e]; linarith
  linarith only [z,mul_le_mul_of_nonneg_right hi (Pnn s0)]

end Crest
