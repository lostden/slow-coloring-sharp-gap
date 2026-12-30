module
public import Crest.Extremal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-! The two-sided comparison principle for the deficit. -/
@[expose] public section
namespace Crest
open Finset

variable {x y z u v n i j k : ℕ} {s t w r q a b c d K : ℝ}

noncomputable def D (x y : ℕ) : ℝ := (x:ℝ) + y - F x y

lemma D_value (x y : ℕ) : D x y = 2*((x:ℝ)+y) - score x y := by
  rw [(model_win _ _).2]
  unfold D
  push_cast
  ring

lemma D_swap (x y : ℕ) : D x y = D y x := by
  unfold D
  rw [F_symm,add_comm]

lemma D_bound (x y : ℕ) : D x y ≤ (x:ℝ)+y := by
  unfold D
  exact sub_le_self _ (by positivity)

lemma D_open (p : 0 < F x y) : ∃ u v, 0 < u ∧ u ≤ x ∧ 0 < v ∧ v ≤ y ∧
    D (x-u) y + (u:ℝ) - v ≤ D x y ∧ D x (y-v) + (v:ℝ) - u ≤ D x y := by
  obtain ⟨u,v,r,s,t,w,l,h⟩ := opening p
  refine ⟨u,v,r,s,t,w,?_⟩
  have h1 : (F x y:ℝ) ≤ F (x-u) y + (v:ℝ) := by exact_mod_cast l
  have h2 : (F x y:ℝ) ≤ F x (y-v) + (u:ℝ) := by exact_mod_cast h
  unfold D
  rw [Nat.cast_sub s,Nat.cast_sub w]
  constructor <;> linarith

lemma D_bid (p : 0 < u) (l : u ≤ x) (r : v ≤ y)
    (a : D (x-u) y + (u:ℝ) - v ≤ K)
    (b : D x (y-v) + (v:ℝ) - u ≤ K) : D x y ≤ K := by
  by_contra! bad
  unfold D at *
  rw [Nat.cast_sub l] at a
  rw [Nat.cast_sub r] at b
  have c : F x y < F (x-u) y + v := by
    exact_mod_cast (show (F x y:ℝ) < F (x-u) y + (v:ℝ) by linarith)
  have d : F x y < F x (y-v) + u := by
    exact_mod_cast (show (F x y:ℝ) < F x (y-v) + (u:ℝ) by linarith)
  exact (Nat.lt_irrefl _) (bid p l r c d)

lemma D_far_step (h : y ≤ x) : D x y ≤ D (x+1) y := by
  have l : (F (x+1) y:ℝ) ≤ F x y + (1:ℝ) := by exact_mod_cast big_gain h
  unfold D
  push_cast
  linarith

lemma D_near_step (h : y < x) : D x (y+1) ≤ D x y := by
  have l : (F x y:ℝ)+1 ≤ F x (y+1) := by exact_mod_cast small_gain h
  unfold D
  push_cast
  linarith

lemma D_far (p : y ≤ x) (h : x ≤ z) : D x y ≤ D z y := by
  induction h with
  | refl => exact le_rfl
  | step hp ih => exact ih.trans (D_far_step (p.trans hp))

lemma D_near (p : y ≤ z) (h : z ≤ x) : D x z ≤ D x y := by
  induction p with
  | refl => exact le_rfl
  | step _ ih => exact (D_near_step h).trans (ih (by omega))

lemma diag_same (x : ℕ) : D (x+1) (x+1) = D (x+1) x := by
  unfold D
  rw [even_step]
  push_cast
  ring

lemma diag_mono (p : x ≤ y) : D x x ≤ D y y := by
  induction p with
  | refl => exact le_rfl
  | step _ ih =>
    rw [diag_same]
    exact ih.trans (D_far_step le_rfl)

lemma diag_low (x y : ℕ) : D x x ≤ D x y := by
  rcases le_total y x with h | h
  · exact D_near h le_rfl
  rw [D_swap x y]
  exact D_far le_rfl h

lemma D_nn (x y : ℕ) : 0 ≤ D x y := by
  have e : D 0 0 = 0 := by simp [D]
  exact e ▸ (diag_mono (Nat.zero_le x)).trans (diag_low x y)

lemma by_deletion (h : y ≤ x) : D x y ≤ D y y + ((x:ℝ)-y) := by
  have e : (F y y:ℝ) ≤ F x y := by exact_mod_cast F_mono h (le_refl y)
  unfold D
  linarith

end Crest
