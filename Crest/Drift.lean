module
public import Crest.Ramp

/-! Time variation of the exponential and the unit bid near the diagonal. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

/-- One opening that works against either possible answer. -/
def Bid (l : Upper) (s q : ℝ) : Prop :=
  ∃ u v : ℕ, 0 < v ∧ v ≤ u ∧ (u:ℝ) ≤ q ∧ W s^2 * u ≤ 6 ∧
    l.L s (q+v) + v - u ≤ l.L s q ∧
    ∀ t : ℝ, Step s t u l.θ → l.L t (q-u) + u - v ≤ l.L s q

lemma Ready.previous (p : l.Ready s) (a : Step s t u l.θ) (short : W s^2*u ≤ 6) :
    4 ≤ t := by
  linarith only [a.corner,mul_le_mul_of_nonneg_left short (Wpos s).le,p.small,p.huge]

lemma Ready.drift (p : l.Ready s) (a : Step s t u l.θ) (short : W s^2*u ≤ 6)
    (r0 : 0 ≤ r) (hr : r ≤ U s) :
    0 ≤ (W t^2 - W s^2)*r ∧ (W t^2 - W s^2)*r ≤ 24*W s^3*u ∧
      24*W s^3*u ≤ 1/2 ∧ 24*W s^3*u ≤ W s^2*u := by
  have w := Wpos s
  have u0 := a.positive
  have g := sub_nonneg.mpr (pow_le_pow_left₀ w.le (Wanti a.order) 2)
  refine ⟨mul_nonneg g r0,(mul_le_mul_of_nonneg_left hr g).trans a.grow,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left short w.le,p.small]
  · linarith only [mul_le_mul_of_nonneg_right p.small (show 0 ≤ W s^2*u by positivity),
      show 0 ≤ W s^2*u by positivity]

lemma Ready.approx (p : l.Ready s) (a : Step s t u l.θ) (short : W s^2*u ≤ 6)
    (r0 : 0 ≤ r) (hr : r ≤ U s) :
    l.E t r ≤ l.E s r + 48*l.c*W s^2*u := by
  obtain ⟨z,h,g,_⟩ := p.drift a short r0 hr
  have w := Wpos s
  have u0 := a.positive
  have b : exp (W t^2*r) ≤ exp (W s^2*r) * (1+48*W s^3*u) := by
    rw [show W t^2*r=W s^2*r+(W t^2-W s^2)*r by ring,exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [exp_short z (h.trans g),h]) (exp_pos _).le
  have d := mul_le_mul_of_nonneg_right (l.E_mono s hr)
    (show 0 ≤ 48*W s^3*u by positivity)
  rw [l.E_peak] at d
  have e := congrArg (fun z => l.c*W s^2*u*z) (Wcancel s)
  unfold E at d ⊢
  linarith only [d,e,mul_le_mul_of_nonneg_left b l.hc.le]

lemma main_gain (l : Upper) (a : Step s t u l.θ) :
    l.amp*P t + l.amp*W s^2*u ≤ l.amp*P s := by
  linarith only [mul_le_mul_of_nonneg_left a.lo (show 0 ≤ l.amp by linarith [l.a0])]

lemma close_bid (p : l.Ready s) (hq : 1 ≤ q) (small : W s^2*q ≤ 2) : l.Bid s q := by
  have hs : 4 ≤ s := by linarith [p.huge]
  have w := Wpos s
  have b : W s^2 ≤ 1 := by nlinarith [p.small]
  have z : q ≤ U s := le_of_mul_le_mul_left (by rw [WWU]; linarith) (pow_pos w 2)
  have g : W s^2*(q+1) ≤ 4 := by linarith
  -- Mark equal amounts in the two classes.
  refine ⟨1,1,by decide,?_,by simpa using hq,by simpa using (show W s^2 ≤ 6 by linarith),?_,?_⟩
  · norm_num
  · simp only [L,Nat.cast_one,l.plateau hs g,l.plateau hs (show W s^2*q ≤ 4 by linarith)]
    linarith
  · intro t a
    rw [Nat.cast_one] at a ⊢
    have sh : W s^2*1 ≤ 6 := by linarith
    have h := (p.drift a sh (show 0 ≤ q-1 by linarith) (by linarith)).2.1
    have j : W t^2*(q-1) ≤ 4 := by linarith [p.small,
      (p.drift a sh (show 0 ≤ q-1 by linarith) (by linarith)).2.2.1,sq_nonneg (W s)]
    unfold L
    rw [l.plateau (p.previous a sh) j,l.plateau hs (show W s^2*q ≤ 4 by linarith)]
    have : 0 ≤ l.amp := by linarith [l.a0]
    linarith [main_gain l a,mul_nonneg this (sq_nonneg (W s))]
end Upper

end Crest
