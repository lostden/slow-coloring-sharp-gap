module
public import Crest.Inward

/-! Induction over actual integer positions, allowing for a reply that crosses the diagonal. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Lower
variable {l : Lower}

lemma base_bound (l : Lower) (s0 : 0 ≤ s) (hs : s ≤ t) (h : q ≤ X s) :
    l.L s q ≤ l.a*P t+l.top t+X t := by
  have a := mul_le_mul_of_nonneg_left (P_mono s0 hs) l.ha.le
  have b := l.top_mono hs
  have t0 := s0.trans hs
  rcases le_total q (U s) with j|j
  · rw [l.L_in j]
    linarith only [a,b,l.E_le j,Xnn t0]
  have st : X s ≤ X t := by
    rcases hs.eq_or_lt with rfl | f
    · exact le_rfl
    exact (X_incr s0 f).le
  have z : W s ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr s0)
  rw [l.L_out j]
  linarith only [a,b,mul_le_mul_of_nonneg_right z (sub_nonneg.mpr j),h,st,Unn s0]

set_option maxHeartbeats 1800000 in
lemma lower_game (l : Lower) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℕ, y ≤ x → ∀ s, 0 ≤ s → X s = (x:ℝ) →
      l.L s (x-(y:ℝ)) ≤ D x y + K := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (0:ℝ)).and l.large_enough)
  have T0 := (hT T le_rfl).1
  let K := l.a*P T+l.top T+X T
  have k0 : 0 ≤ K := add_nonneg (add_nonneg (mul_nonneg l.ha.le (Pnn T0))
    (l.top_pos T).le) (Xnn T0)
  refine ⟨K,k0,?_⟩
  intro x y hy s s0 ex
  generalize eq : x+y = n
  induction n using Nat.strong_induction_on generalizing x y s with
  | h n ih =>
    let q : ℝ := x-(y:ℝ)
    have q0 : 0 ≤ q := sub_nonneg.mpr (by exact_mod_cast hy)
    change l.L s q ≤ D x y + K
    by_cases below : s ≤ T
    · have h : q ≤ X s := by rw [ex]; exact sub_le_self _ (Nat.cast_nonneg _)
      exact (l.base_bound s0 below h).trans (le_add_of_nonneg_left (D_nn x y))
    have R := (hT s (le_of_not_ge below)).2
    by_cases outside : 2*U s ≤ q
    · have m := R.outside outside
      rw [ex] at m
      have z : 0 < (x:ℝ) := by
        rw [← ex]
        unfold X
        have : 0 < s := by linarith [R.one]
        positivity
      have a := le_of_mul_le_mul_left (m.trans (square hy)) (show 0 < 4*(x:ℝ) by positivity)
      exact a.trans (le_add_of_nonneg_right k0)
    have h := le_of_not_ge outside
    by_cases zero : F x y = 0
    · have g := (R.inside h).trans R.long_side
      rw [ex] at g
      unfold D
      rw [zero,Nat.cast_zero]
      linarith [Nat.cast_nonneg (α:=ℝ) y]
    obtain ⟨u,v,u0,ux,v0,vy,f,g⟩ := D_open (show 0 < F x y by omega)
    have z := ih _ (by show x+(y-v)<n; omega) x (y-v) (by omega) s s0 ex rfl
    rw [Nat.cast_sub vy,show (x:ℝ)-(y-v:ℝ)=q+v by dsimp [q]; ring] at z
    have vn := Nat.cast_nonneg (α:=ℝ) v
    by_cases works : (u:ℝ)-v ≤ l.L s (q+v)-l.L s q
    · linarith only [works,z,g]
    have pos : v < u := by
      by_contra! neg
      have r := l.L_mono s (show q ≤ q+v by linarith)
      linarith [show (u:ℝ) ≤ v by exact_mod_cast neg]
    have e1 : (1:ℝ) ≤ u-(v:ℝ) := by
      have : (v:ℝ)+1 ≤ u := by exact_mod_cast pos
      linarith
    by_cases paid : l.L s q ≤ (u:ℝ)-v
    · linarith only [f,paid,k0,D_nn (x-u) y]
    obtain ⟨t,t0,et⟩ := X_range (Nat.cast_nonneg (α:=ℝ) (x-u))
    have et' := et.trans (Nat.cast_sub ux)
    have p := R.inward t0 (show X s-X t=(u:ℝ) by linarith) q0 h vn e1
      (le_of_not_ge paid) (le_of_not_ge works)
    by_cases ok : y ≤ x-u
    · have aux := ih _ (by show x-u+y<n; omega) (x-u) y ok t t0 et rfl
      have l0 : (y:ℝ) ≤ ↑(x-u) := by exact_mod_cast ok
      rw [Nat.cast_sub ux] at l0 aux
      rw [max_eq_left (show 0 ≤ q-u by dsimp [q]; linarith),
        show q-u=(x:ℝ)-u-y by dsimp [q]; ring] at p
      linarith only [aux,p,f]
    have aux := ih _ (by show x-u+(x-u)<n; omega) (x-u) (x-u) le_rfl t t0 et rfl
    have l0 : (↑(x-u):ℝ) ≤ y := by exact_mod_cast (le_of_not_ge ok)
    rw [Nat.cast_sub ux] at l0
    rw [sub_self] at aux
    rw [max_eq_right (show q-u ≤ 0 by dsimp [q]; linarith)] at p
    linarith only [aux,p,f,diag_low (x-u) y]

end Lower

end Crest
