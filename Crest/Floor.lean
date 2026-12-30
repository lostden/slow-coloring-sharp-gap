module
public import Crest.Lower

/-! Every coefficient below one is valid up to a fixed additive error. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h l j η ε : ℝ}

lemma make_lower (e0 : 0 < ε) (e1 : ε ≤ 1/100) :
    ∃ l : Lower, l.a = 1-20*ε := by
  let b := 1-ε
  have b0 : 0 < b := by dsimp [b]; linarith
  let c := 1+2000/(ε*b)
  have c1 : 1 ≤ c := by
    unfold c
    exact le_add_of_nonneg_right (by positivity)
  have big : 2000 ≤ ε*b*c := by
    dsimp [c]
    rw [mul_add,mul_one,mul_div_cancel₀ _ (show ε*b ≠ 0 by positivity)]
    linarith [mul_pos e0 b0]
  exact ⟨⟨1-20*ε,b,c,ε,e0,e1,by linarith,b0,by dsimp [b]; linarith,
    by dsimp [b]; nlinarith,c1,big⟩,rfl⟩

theorem diagonal_lower (ha : a < 1) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ x : ℕ, ∀ s, 0 ≤ s → X s = (x:ℝ) → a * P s ≤ D x x + K := by
  let δ := min ((1-a)/20) (1/100)
  have d0 : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨l,e⟩ := make_lower d0 (min_le_right _ _)
  obtain ⟨K,k0,b⟩ := l.lower_game
  refine ⟨K,k0,?_⟩
  intro x s s0 h
  have z := b x x le_rfl s s0 h
  rw [sub_self,l.L_in (Unn s0)] at z
  have d : δ ≤ (1-a)/20 := min_le_left _ _
  have hi : a ≤ l.a := by rw [e]; linarith
  linarith only [z,mul_le_mul_of_nonneg_right hi (Pnn s0),l.E_low s le_rfl,l.hc]

end Crest
