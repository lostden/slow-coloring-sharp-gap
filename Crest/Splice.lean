module
public import Crest.Slide

/-! An inward move that crosses the boundary between the two profiles. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma splice_taylor (l : Upper) (s : ℝ) (h : r ≤ u) :
    l.E s (U s+(r-u)) ≤ l.c*exp s+l.c*W s*(r-u)+3/4*l.c*W s^3*(r-u)^2 := by
  rw [l.E_add,l.E_peak,show W s^2*(r-u) = -(W s^2*(u-r)) by ring]
  have w := Wpos s
  have c := l.hc
  have b := mul_le_mul_of_nonneg_left
    (neg_quad (mul_nonneg (sq_nonneg (W s)) (sub_nonneg.mpr h)))
    (show 0 ≤ l.c*exp s by positivity)
  have j := congrArg (fun z => l.c*W s*(r-u)*z) (Wcancel s)
  have k := congrArg (fun z => l.c*W s^3*(r-u)^2*z) (Wcancel s)
  linarith only [j,k,b]

lemma splice (l : Upper) (s : ℝ) (h : r ≤ u) (r0 : 0 ≤ r) :
    l.E s (U s+(r-u)) + l.G s r*u ≤ l.R s r + 3/4*l.c*W s^3*u^2 := by
  have c := l.hc
  have w := Wpos s
  have d : 0 ≤ 2*u-r := by linarith
  have a := mul_le_mul_of_nonneg_right (show l.k ≤ 3/4*l.c by linarith [l.k_small])
    (show 0 ≤ W s^3*r*(2*u-r) by positivity)
  unfold G R
  linarith only [a,l.splice_taylor s h]

lemma crossing (p : l.Ready s) (a : Step s t u l.θ) (short : W s^2*u ≤ 6)
    (h : U s ≤ q) (h1 : q-u ≤ U s) (uq : u ≤ q) :
    l.profile t (q-u) + l.G s (q-U s)*u ≤ l.profile s q +
      3/4*l.c*W s^3*u^2 + 48*l.c*W s^2*u := by
  have g : 4 ≤ W s^2*(q-u) := by
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (W s)),p.huge,WWU s,short]
  have f : l.H ≤ l.E s (q-u) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr g) l.hc.le
  have j := l.splice s (show q-U s ≤ u by linarith) (sub_nonneg.mpr h)
  rw [show U s+(q-U s-u)=q-u by ring] at j
  have k := p.approx a short (sub_nonneg.mpr uq) h1
  have w := Wpos s
  have c := l.hc
  have b := a.positive
  have v : 0 ≤ 48*l.c*W s^2*u := by positivity
  have e := (l.major t (q-u)).trans (max_le (by linarith only [f,v]) k)
  rw [l.ramp (by linarith [p.huge]) h]
  linarith only [e,j]
end Upper

end Crest
