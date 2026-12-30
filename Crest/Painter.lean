module
public import Crest.Taylor
public import Crest.Step

/-! Painter uses a growing exponential near balance, continued by a line beyond the transition. -/
@[expose] public section
namespace Crest
open Finset

open Real Filter Topology

variable {s t w r q a b c d K p u v e h j η ε : ℝ}

/-- Fixed slack and amplitude of a lower comparison. -/
structure Lower where
  a : ℝ
  b : ℝ
  c : ℝ
  η : ℝ
  hη : 0 < η
  hη1 : η ≤ 1/100
  ha : 0 < a
  hb : 0 < b
  hb1 : b < 1
  fit : a*(1+η) ≤ b*(1-10*η)
  hc : 1 ≤ c
  big : 2000 ≤ η*b*c

namespace Lower

variable (l : Lower)

lemma small_a : l.a ≤ 1-10*l.η := by
  have := l.hη
  nlinarith [l.fit,l.hη1,l.hb1,l.ha]

lemma enough : 1 ≤ l.η*l.c := by
  have := l.hc
  linarith only [l.big,mul_le_mul_of_nonneg_right l.hb1.le
    (mul_nonneg l.hη.le (show 0 ≤ l.c by linarith))]

noncomputable def E (s q : ℝ) := l.c * exp (l.b * W s^2 * q)
noncomputable def top (s : ℝ) := l.c * exp (l.b * s)

noncomputable def L (s q : ℝ) :=
  l.a * P s + if q ≤ U s then l.E s q else l.top s + W s*(q-U s)

structure Ready (s : ℝ) : Prop where
  large : 100 ≤ l.η*s
  tiny : W s ≤ l.η/2000
  ceiling : W s*l.top s ≤ l.η/100

lemma large_enough : ∀ᶠ s in atTop, l.Ready s := by
  have T : Tendsto (fun s : ℝ => l.η*s) atTop atTop :=
    tendsto_id.const_mul_atTop l.hη
  have w : Tendsto W atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have hh : Tendsto (fun s : ℝ => exp (-((1-l.b)*s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr l.hb1))
  have hh1 : Tendsto (fun s => W s*l.top s) atTop (𝓝 0) := by
    have e : (fun s => W s*l.top s) = fun s => l.c * exp (-((1-l.b)*s)) := by
      funext s
      rw [W,top,mul_left_comm,← exp_add]
      congr 2
      ring
    rw [e]
    simpa using hh.const_mul l.c
  have := l.hη
  filter_upwards [T.eventually (eventually_ge_atTop 100),
    w.eventually (Iio_mem_nhds (show 0 < l.η/2000 by positivity)),
    hh1.eventually (Iio_mem_nhds (show 0 < l.η/100 by positivity))] with s hs h1 h2
  exact ⟨hs,le_of_lt h1,le_of_lt h2⟩

lemma exp_top (s : ℝ) : l.E s (U s) = l.top s := by
  rw [E,mul_assoc,WWU,top]

lemma E_mono (s : ℝ) (h : q ≤ r) : l.E s q ≤ l.E s r := by
  have := l.hc
  have := l.hb
  have := Wpos s
  unfold E
  gcongr

lemma E_le (h : q ≤ U s) : l.E s q ≤ l.top s :=
  (l.E_mono s h).trans (l.exp_top s).le

lemma E_low (s : ℝ) (h : 0 ≤ q) : l.c ≤ l.E s q := by
  simpa [E] using l.E_mono s h

lemma top_pos (s : ℝ) : 0 < l.top s :=
  mul_pos (by linarith [l.hc]) (exp_pos _)

lemma L_in (h : q ≤ U s) : l.L s q = l.a*P s+l.E s q := by
  simp [L,h]

lemma L_out (h : U s ≤ q) : l.L s q = l.a*P s+l.top s+W s*(q-U s) := by
  rcases h.eq_or_lt with e|v
  · rw [← e,l.L_in le_rfl,l.exp_top,sub_self,mul_zero,add_zero]
  simp [L,v.not_ge,add_assoc]

lemma L_mono (s : ℝ) (h : q ≤ r) : l.L s q ≤ l.L s r := by
  rcases le_total r (U s) with t|t
  · rw [l.L_in (h.trans t),l.L_in t]
    exact add_le_add_right (l.E_mono s h) _
  rw [l.L_out t]
  rcases le_total q (U s) with j|j
  · rw [l.L_in j]
    linarith only [l.E_le j,mul_nonneg (Wpos s).le (sub_nonneg.mpr t)]
  rw [l.L_out j]
  linarith only [mul_le_mul_of_nonneg_left h (Wpos s).le]

end Lower

end Crest
