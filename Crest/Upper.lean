module
public import Crest.Ends

/-! Induction over the two smaller games proves the upper comparison. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

set_option maxHeartbeats 1500000 in
theorem upper_game (l : Upper) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℕ, y ≤ x → ∀ s, 0 ≤ s → X s = (x:ℝ) →
      D x y ≤ l.L s (x-(y:ℝ)) + K := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (0:ℝ)).and l.large_enough)
  have T0 := (hT T le_rfl).1
  let K := 2*X T
  have k0 : 0 ≤ K := mul_nonneg (by norm_num) (Xnn T0)
  refine ⟨K,k0,?_⟩
  intro x y hy s s0 ex
  generalize eq : x+y = n
  induction n using Nat.strong_induction_on generalizing x y s with
  | h n ih =>
    let q : ℝ := x-(y:ℝ)
    change D x y ≤ l.L s q + K
    by_cases below : s ≤ T
    · have b : X s ≤ X T := by
        rcases below.eq_or_lt with rfl | f
        · exact le_rfl
        exact (X_incr s0 f).le
      have r : (y:ℝ) ≤ x := by exact_mod_cast hy
      unfold K
      linarith only [b,r,ex,D_bound x y,l.L_nn s0 q]
    have p := (hT s (le_of_not_ge below)).2
    rcases hy.eq_or_lt with rfl | lt
    · cases y with
      | zero =>
        have z := D_bound 0 0
        rw [Nat.cast_zero] at z
        linarith only [z,l.L_nn s0 q,k0]
      | succ j =>
        have f := ih _ (by show j+1+j<n; omega) (j+1) j (by omega) s s0 ex rfl
        rw [diag_same]
        rw [show q=0 by dsimp [q]; ring, ← diagonal_step p]
        rw [show (↑(j+1) : ℝ)-j=1 by push_cast; ring] at f
        exact f
    have q1 : 1 ≤ q := by
      have g : (y:ℝ)+1 ≤ x := by exact_mod_cast lt
      dsimp [q]; linarith
    by_cases far : 8 ≤ l.k*W s^3*q
    · obtain ⟨t,t0,et⟩ := X_range (Nat.cast_nonneg (α:=ℝ) y)
      have f := ih _ (by show y+y<n; omega) y y le_rfl t t0 et rfl
      have ts : t ≤ s := X_le s0 (by rw [ex,et]; exact_mod_cast hy)
      have b := mul_le_mul_of_nonneg_left (P_mono t0 ts) (show 0 ≤ l.amp by linarith [l.a0])
      rw [sub_self,L,l.at_zero t t0] at f
      have m : D x y ≤ D y y + q := by_deletion hy
      unfold L
      linarith only [f,b,m,overshoot p far]
    have sm := le_of_not_ge far
    obtain ⟨u,v,v0,vu,uq,sh,out,inn⟩ := find_bid p q1 sm
    have uv : u + y ≤ x := by
      have b : (u:ℝ)+y ≤ x := by dsimp [q] at uq; linarith
      exact_mod_cast b
    have uy : u ≤ y := by
      have b := enough p sm sh
      rw [ex] at b
      dsimp [q] at b
      exact_mod_cast (show (u:ℝ) ≤ y by linarith)
    have ux : u ≤ x := by omega
    have vy : v ≤ y := by omega
    obtain ⟨t,t0,et⟩ := X_range (Nat.cast_nonneg (α:=ℝ) (x-u))
    have m := p.step t0 (Nat.cast_nonneg (α:=ℝ) u)
      (by rw [ex,et,Nat.cast_sub ux]; ring) sh
    apply D_bid (by show 0 < u; omega) ux vy
    · have f := ih _ (by show x-u+y<n; omega) (x-u) y (by omega) t t0 et rfl
      rw [Nat.cast_sub ux,show (x:ℝ)-u-y=q-u by dsimp [q]; ring] at f
      linarith only [f,inn t m]
    · have f := ih _ (by show x+(y-v)<n; omega) x (y-v) (by omega) s s0 ex rfl
      rw [Nat.cast_sub vy,show (x:ℝ)-(y-v:ℝ)=q+v by dsimp [q]; ring] at f
      linarith only [f,out]
end Upper

end Crest
