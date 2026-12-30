module
public import Crest.Shift

/-! A two-sided move within the quadratic region. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

namespace Upper
variable {l : Upper}

lemma slide_cost (l : Upper) (s r : ℝ) (z : 0 ≤ d) (j : d ≤ u) :
    l.R s (r + (d-u)) ≤ l.R s r + l.G s r*(d-u) + l.k*W s^3*u^2 := by
  have k := l.hk
  have w := Wpos s
  rw [l.R_inc]
  have b : (d-u)^2 ≤ u^2 := by nlinarith
  gcongr

lemma ramp_step (p : l.Ready s) (a : Step s t u l.θ) (short : W s^2*u ≤ 6)
    (h : U s ≤ q-u) :
    l.profile t (q-u) + l.G s (q-U s)*u ≤ l.profile s q + l.k*W s^3*u^2 +
      ((2+l.η)*W s*l.G s (q-U s)+l.η*(l.G s (q-U s))^2)*u := by
  obtain ⟨z,j,b⟩ := shift_width p a
  have y : U s ≤ q := by linarith [a.positive]
  rw [l.ramp (p.previous a short) (by linarith),l.ramp (by linarith [p.huge]) y]
  have d := shift_earlier a (show 0 ≤ q-u-U t by linarith)
    (show q-u-U t ≤ q-U s by linarith)
  have f := l.slide_cost s (q-U s) z (j.trans b)
  rw [show q-U s + (U s-U t-u) = q-u-U t by ring] at f
  have m := mul_le_mul_of_nonneg_left j (l.slope_pos s (sub_nonneg.mpr y)).le
  linarith only [m,d,f]

lemma outward (p : l.Ready s) (h : U s ≤ q) (v0 : 0 ≤ v) :
    l.profile s (q+v) = l.profile s q + l.G s (q-U s)*v + l.k*W s^3*v^2 := by
  have a : 4 ≤ s := by linarith [p.huge]
  rw [l.ramp a h,l.ramp a (by linarith),show q+v-U s=q-U s+v by ring,l.R_inc]
end Upper

end Crest
