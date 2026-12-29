import Patterns.AxisFlowTinySecond

/-!
# Excluding the smallest compact radii

The central lower bound is incompatible with the
strict upper bound forced by the tail of a negative
integral. The conclusion concerns compact candidates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem CompactScan.tiny_integral (h : CompactScan c z x) (hx : x ≤ 1/1000000000) :
    Density.profile c.p x z/10 ≤ ∫ u in (0:ℝ)..16, pulseRead c z x (1+1/10^12) u := by
  have hh := zero_le_one.trans h.height
  have hf := h.center.pulse_read_cont h.data.weight (1+1/10^12)
  have ha : (∫ u in (0:ℝ)..8, Density.profile c.p x z*(u^2*bellModel u-tinyError u)) ≤
      ∫ u in (0:ℝ)..8, pulseRead c z x (1+1/10^12) u := by
    have hc : Continuous (fun u => Density.profile c.p x z*(u^2*bellModel u-tinyError u)) :=
      continuous_const.mul (tiny_model_continuous.sub tiny_error_continuous)
    apply intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)
    exact fun _ hu => h.tiny_central hx hu.1 hu.2
  have hb : (∫ _ in (8:ℝ)..16, -(Density.profile c.p x z/1000)) ≤
      ∫ u in (8:ℝ)..16, pulseRead c z x (1+1/10^12) u := by
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hf.intervalIntegrable _ _)
    exact fun _ hu => h.tiny_mid hx hu.1 hu.2
  rw [intervalIntegral.integral_const_mul] at ha
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 8) (hf.intervalIntegrable 8 16)]
  linarith only [ha,hb,mul_le_mul_of_nonneg_left tiny_net hh,hh]

theorem CompactScan.radius_floor (h : CompactScan c z x) : 1/1000000000 < x := by
  by_contra! hx
  linarith only [h.tiny_integral hx,h.tiny_center hx,h.height]

end Patterns.Weighted.AxisFlow
