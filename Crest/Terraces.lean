module
public import Crest.Deficit

/-! Square regions of constant deficit, and a lower bound away from the diagonal. -/
@[expose] public section
namespace Crest
open Finset

variable {x y z u v n i j k : ℕ} {s t w r q a b c d K : ℝ}

lemma F_pos (a : 0 < x) (b : 0 < y) : 0 < F x y :=
  bid (u:=1) (v:=1) (by omega) a b (by omega) (by omega)

lemma drop_lag (p : y+1 ≤ x) (h : D x (y+1) = D x x)
    (same : D (y+1) (y+1) = D x x) : D x y = D x x := by
  apply le_antisymm _ (diag_low x y)
  obtain ⟨u,v,hu,ux,hv,vy,a,b⟩ := D_open (F_pos (by omega) (by omega : 0 < y+1) (x:=x))
  have r := diag_low (y+1) (x-u)
  rw [D_swap (y+1) (x-u)] at r
  have l := D_near (x:=x) (show y+1-v ≤ y by omega) (by omega)
  linarith

theorem terrace (h : y ≤ x) (d : D y y = D x x) : D x (y-1) = D x x := by
  generalize eq : x-y = k
  induction k generalizing y with
  | zero =>
    have e : y = x := by omega
    subst y
    cases x with
    | zero => rfl
    | succ i => rw [Nat.add_sub_cancel,← diag_same]
  | succ k ih =>
    have e : D (y+1) (y+1) = D x x :=
      le_antisymm (diag_mono (by omega)) (d ▸ diag_mono (Nat.le_succ y))
    have z := ih (y:=y+1) (by omega) e (by omega)
    rw [Nat.add_sub_cancel] at z
    cases y with
    | zero => exact z
    | succ j =>
      rw [Nat.add_sub_cancel]
      exact drop_lag h z d

lemma line (x y : ℕ) (p : 0 < a) :
    (F x y:ℝ) ≤ a*x + y/a := by
  generalize eq : x+y = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases z : F x y = 0
    · rw [z,Nat.cast_zero]
      positivity
    obtain ⟨u,v,r,s,t,w,l,h⟩ := opening (show 0 < F x y by omega)
    have h1 : (F x y:ℝ) ≤ F (x-u) y + (v:ℝ) := by exact_mod_cast l
    have h2 : (F x y:ℝ) ≤ F x (y-v) + (u:ℝ) := by exact_mod_cast h
    by_cases small : (v:ℝ) ≤ a*u
    · have f := ih _ (by show x-u+y < n; omega) (x-u) y rfl
      rw [Nat.cast_sub s] at f
      linarith
    · have f := ih _ (by show x+(y-v) < n; omega) x (y-v) rfl
      rw [Nat.cast_sub w,sub_div] at f
      have : (u:ℝ) ≤ v/a := (le_div_iff₀ p).mpr (by linarith)
      linarith

theorem square (h : y ≤ x) : ((x:ℝ)-y)^2 ≤ 4*x*D x y := by
  by_cases hx : x = 0
  · subst x; have : y = 0 := by omega
    simp [this]
  have x0 : 0 < (x:ℝ) := by positivity
  have y0 : 0 ≤ (y:ℝ) := Nat.cast_nonneg _
  have p : 0 < ((x:ℝ)+y)/(2*x) := by positivity
  have t := line x y p
  have h1 : 0 < (x:ℝ)+y := by positivity
  field_simp at t
  apply le_of_mul_le_mul_left _ h1
  unfold D
  linarith only [mul_le_mul_of_nonneg_left t x0.le,mul_nonneg (sq_nonneg ((x:ℝ)-y)) (sub_nonneg.mpr (show (y:ℝ) ≤ x by exact_mod_cast h))]

end Crest
