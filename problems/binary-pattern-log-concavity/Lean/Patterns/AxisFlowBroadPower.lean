import Patterns.AxisFlowBroadTotal

/-!
# Removing one step for the coefficient formula

The coefficient uses r minus one copies of the root.
Pay for the omitted factor before projecting to the
real part.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_previous (hr : 1 ≤ r) (hd : 0 ≤ d) (hl : d ≤ 1/20)
    (hh : ‖A-1‖ ≤ 3/2*d^2) (ha : ‖A^(r-1)‖ ≤ bellWeight u)
    (hb : ‖A^r-(bellModel u:ℂ)‖ ≤ 3*u^2*d*bellWeight u)
    (hc : |(A^r-(bellModel u:ℂ)).re| ≤ (10*u^2+5*u^4)*d^2*bellWeight u) :
    ‖A^(r-1)-(bellModel u:ℂ)‖ ≤ (1+3*u^2)*d*bellWeight u ∧
      |(A^(r-1)-(bellModel u:ℂ)).re| ≤ (2+10*u^2+5*u^4)*d^2*bellWeight u := by
  have hw : 0 ≤ bellWeight u := (Real.exp_pos _).le
  have he : A^(r-1)-(bellModel u:ℂ) =
      (A^r-(bellModel u:ℂ))-A^(r-1)*(A-1) := by
    rw [mul_sub,mul_one,← pow_succ,Nat.sub_add_cancel hr]
    ring
  have hn : ‖A^(r-1)*(A-1)‖ ≤ bellWeight u*(3/2*d^2) := by
    rw [norm_mul]
    exact mul_le_mul ha hh (norm_nonneg _) hw
  rw [he]
  constructor
  · apply (norm_sub_le _ _).trans
    linarith only [hb,hn,mul_le_mul_of_nonneg_right hl (mul_nonneg hd hw),mul_nonneg hd hw]
  rw [Complex.sub_re]
  apply (abs_sub_le _ 0 _).trans
  rw [sub_zero,zero_sub,abs_neg]
  linarith only [hc,(Complex.abs_re_le_norm _).trans hn,mul_nonneg (sq_nonneg d) hw]

theorem BroadWindow.power (h : BroadWindow c z x b m) (hu : 0 ≤ u)
    (hl : (m:ℝ)*(u/waveSD c z x) ≤ 1/20)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B) :
    let d := (m:ℝ)*(u/waveSD c z x)
    let X := A^(slotsAt c-1)
    ‖X-(bellModel u:ℂ)‖ ≤ (1+3*u^2)*d*bellWeight u ∧
      |(X-(bellModel u:ℂ)).re| ≤ (2+10*u^2+5*u^4)*d^2*bellWeight u := by
  have ht := div_nonneg hu (h.data.center.pulse_sd h.data.weight).le
  have hk := h.data.large.trans (slot_range c).1
  have hv := h.small_angle hl ht
  obtain ⟨ha,hb⟩ := h.root ht hl hq
  have hs := h.variance (u/waveSD c z x)
  rw [h.data.standard] at hv ha hb hs
  have he := mul_div_cancel₀ (u^2) (slots_pos c).ne'
  have hd := mul_nonneg (Nat.cast_nonneg m) ht
  obtain ⟨hn,hr⟩ := broad_total (by omega) (by positivity) hv he hd hl hs ha hb
  exact broad_previous (by omega) hd hl (h.distance ht hl hq).2 (h.power_decay hu hl hq) hn hr

end Patterns.Weighted.AxisFlow
