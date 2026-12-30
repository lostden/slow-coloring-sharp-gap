module
public import Crest.Outer

/-! Crossing the transition in the outward direction. The integer gap in the bids enters through discrete_loss. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Lower
variable {l : Lower}

lemma Ready.steep (R : l.Ready s) (h : q ≤ U s) :
    l.E s q*(l.b*W s^2) ≤ W s/4 := by
  have w := Wpos s
  have b := l.hb
  have e1 := mul_le_mul_of_nonneg_right (l.E_le h) (show 0 ≤ l.b*W s^2 by positivity)
  have e2 := mul_le_mul_of_nonneg_left l.hb1.le (mul_nonneg (l.top_pos s).le (sq_nonneg (W s)))
  have e3 := mul_le_mul_of_nonneg_left (show W s*l.top s ≤ 1/4 by linarith [R.ceiling,l.hη1]) w.le
  linarith only [e1,e2,e3]

lemma E_add (l : Lower) (s q v : ℝ) :
    l.E s (q+v) = l.E s q * exp (l.b*W s^2*v) := by
  rw [E,E,mul_add,exp_add,← mul_assoc]

lemma split_charge (h : q ≤ U s) (v0 : 0 ≤ v) (l : Lower) :
    ∃ j : ℝ, 0 ≤ j ∧ j ≤ v ∧ l.L s (q+v)-l.L s q =
      l.E s q * (exp (l.b*W s^2*j)-1) + W s*(v-j) := by
  rw [l.L_in h]
  rcases le_total (q+v) (U s) with h1|h1
  · refine ⟨v,v0,le_rfl,?_⟩
    rw [l.L_in h1,l.E_add]
    ring
  refine ⟨U s-q,sub_nonneg.mpr h,by linarith,?_⟩
  have e := l.E_add s q (U s-q)
  rw [show q+(U s-q)=U s by ring,l.exp_top] at e
  rw [l.L_out h1,e]
  ring

lemma Ready.charge (R : l.Ready s) (h : q ≤ U s) (v0 : 0 ≤ v)
    (p : l.L s (q+v)-l.L s q ≤ e) : l.E s q * (l.b*W s^2)*v ≤ e := by
  obtain ⟨j,_,jv,k⟩ := split_charge h v0 l
  have z := mul_le_mul_of_nonneg_left (add_one_le_exp (l.b*W s^2*j))
    (show 0 ≤ l.E s q by unfold E; exact mul_nonneg (by linarith [l.hc]) (exp_pos _).le)
  have f := mul_le_mul_of_nonneg_right (show l.E s q*(l.b*W s^2) ≤ W s by
    linarith [R.steep h,Wpos s]) (sub_nonneg.mpr jv)
  rw [k] at p
  linarith only [p,z,f]

lemma Ready.paid (R : l.Ready s) (h : q ≤ U s) (v0 : 0 ≤ v) (e1 : 1 ≤ e)
    (p : l.L s (q+v)-l.L s q ≤ e) (K1 : 1 ≤ l.E s q) :
    l.E s q * (1-exp (-(l.b*W s^2*(v+e)))) ≤
      e - e/(l.E s q+1) + l.E s q*(l.b*W s^2)*e := by
  obtain ⟨j,j0,jv,k⟩ := split_charge h v0 l
  rw [k] at p
  have w := Wpos s
  have b := l.hb
  have d := discrete_loss K1 e1 (mul_nonneg w.le (sub_nonneg.mpr jv)) p
  have a1 := exp_loss (-(l.b*W s^2*j)) (-(l.b*W s^2*(v+e)))
  have a2 := mul_le_mul_of_nonneg_left
    (exp_le_one_iff.mpr (show -(l.b*W s^2*j) ≤ 0 by exact neg_nonpos.mpr (by positivity)))
    (show 0 ≤ -(l.b*W s^2*j)- -(l.b*W s^2*(v+e)) by
      linarith [mul_nonneg (show 0 ≤ l.b*W s^2 by positivity) (show 0 ≤ v+e-j by linarith)])
  have a3 := mul_le_mul_of_nonneg_left (a1.trans a2) (show 0 ≤ l.E s q by linarith)
  linarith only [a3,d,mul_le_mul_of_nonneg_right (R.steep h) (sub_nonneg.mpr jv)]

end Lower

end Crest
