module
public import Crest.Score

/-! Moving one vertex toward balance cannot lower the score. -/
@[expose] public section
namespace Crest
open Finset

variable {x y u v k n : ℕ}

private lemma both (n : ℕ) : ∀ x y : ℕ, x + y = n →
    (y ≤ x → F (x+1) y ≤ F x y + 1) ∧
    (y < x → F x y + 1 ≤ F x (y+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y eq
    constructor
    · intro p
      by_cases z : F (x+1) y = 0
      · omega
      obtain ⟨u,v,a,b,c,d,l,r⟩ := opening (show 0 < F (x+1) y by omega)
      by_cases one : v = 1
      · have := F_mono (show x+1-u ≤ x by omega) (le_refl y)
        omega
      have t := (ih _ (by show x+(y-v)<n; omega) x (y-v) rfl)
      have s := t.1 (by omega)
      have m := t.2 (by omega)
      have inc : F (x+1) (y-v) ≤ F x (y-(v-1)) := by
        rw [show y-(v-1) = y-v+1 by omega]
        omega
      by_cases two : u = 1
      · have := F_mono (le_refl x) (show y-(v-1) ≤ y by omega)
        omega
      apply Nat.sub_le_iff_le_add.mp
      apply bid (u:=u-1) (v:=v-1) (by omega) (by omega) (by omega)
      · rw [show x-(u-1) = x+1-u by omega]
        omega
      · omega
    · intro p
      refine bid (u:=1) (v:=1) (by omega) (by omega) (by omega) ?_ ?_
      · by_cases e : x = y+1
        · rw [e,Nat.add_sub_cancel,F_symm y (y+1)]
        have s := ih _ (by show x-1+y<n; omega) (x-1) y rfl
        have a := s.1 (by omega)
        have b := s.2 (by omega)
        rw [Nat.sub_add_cancel (show 1 ≤ x by omega)] at a
        omega
      · rw [Nat.add_sub_cancel]

theorem big_gain (h : y ≤ x) : F (x+1) y ≤ F x y + 1 :=
  (both _ _ _ rfl).1 h

theorem small_gain (h : y < x) : F x y + 1 ≤ F x (y+1) :=
  (both _ _ _ rfl).2 h

theorem balance (h : y < x) : F (x+1) y ≤ F x (y+1) :=
  (big_gain h.le).trans (small_gain h)

theorem even_step (x : ℕ) : F (x+1) (x+1) = F (x+1) x + 1 := by
  apply le_antisymm _ (small_gain (by omega))
  by_cases z : F (x+1) (x+1) = 0
  · omega
  obtain ⟨u,v,a,b,c,d,l,r⟩ := opening (show 0 < F (x+1) (x+1) by omega)
  have aux (t : ℕ) (p : 0 < t) (q : t ≤ x+1) :
      F (x+1) (x+1-t) + t ≤ F (x+1) x + 1 := by
    generalize e : x+1-t = y
    have step : ∀ i : ℕ, i ≤ x → F (x+1) i + x ≤ F (x+1) x + i := by
      intro i hi
      generalize ez : x-i = z
      induction z generalizing i with
      | zero => rw [show i = x by omega]
      | succ j ih =>
        have := ih (i+1) (by omega) (by omega)
        have := small_gain (show i < x+1 by omega)
        omega
    have := step y (by omega)
    omega
  rw [F_symm (x+1-u)] at l
  have := aux u a b
  have := aux v c d
  omega

end Crest
