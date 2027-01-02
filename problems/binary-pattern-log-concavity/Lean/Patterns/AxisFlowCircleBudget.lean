import Patterns.AxisFlowCirclePrimitive

/-!
# Total error outside the central window

The constant from the second branch is multiplied
by the length of the entire semicircle. Retaining
this length keeps the estimate uniform in k.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem circle_budget (hv : 34 < v) (hh : 0 ≤ H) :
    (∫ u in (16:ℝ)..(v*π), H*(circleCap u+circleOther v)) ≤ H/50000 := by
  have hp : 0 < v := by linarith only [hv]
  have hl : 16 ≤ v*π := by
    linarith only [hv,mul_lt_mul_of_pos_left Real.pi_gt_three hp]
  have hi := circle_cap_continuous.intervalIntegrable (μ:=volume) 16 (v*π)
  have hj : IntervalIntegrable (fun _ => circleOther v) volume 16 (v*π) :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_const,smul_eq_mul,show H/50000=H*(1/50000) by ring]
  apply mul_le_mul_of_nonneg_left _ hh
  have hn : 0 ≤ circleOther v := by unfold circleOther; positivity
  linarith only [circle_leading_total hl,circle_other_total hv,hn]

theorem CompactScan.tiny_tail (h : CompactScan c z x) (hu : x ≤ 1/1000000000) :
    |(∫ u in (16:ℝ)..pulseEnd c z x, pulseRead c z x (1+1/10^12) u)| ≤
      Density.profile c.p x z/50000 := by
  have hh := zero_le_one.trans h.height
  have hv : 16 ≤ pulseEnd c z x := by linarith only [h.data.full]
  have hc : Continuous (fun u => Density.profile c.p x z*
      (circleCap u+circleOther (waveSD c z x))) :=
    continuous_const.mul (circle_cap_continuous.add continuous_const)
  rw [← Real.norm_eq_abs]
  apply le_trans _ (circle_budget h.data.deviation hh)
  apply intervalIntegral.norm_integral_le_of_norm_le hv _
    (hc.intervalIntegrable 16 (pulseEnd c z x))
  apply Filter.Eventually.of_forall
  intro u ht
  rw [Real.norm_eq_abs]
  apply (h.tiny_read hu (by linarith only [ht.1]) ht.2).trans
  exact mul_le_mul_of_nonneg_left (add_le_add (circle_cap ht.1.le) le_rfl) hh

theorem CompactScan.tiny_center (h : CompactScan c z x) (hu : x ≤ 1/1000000000) :
    (∫ u in (0:ℝ)..16, pulseRead c z x (1+1/10^12) u) < Density.profile c.p x z/50000 := by
  have ht := h.area
  have hf := h.center.pulse_read_cont h.data.weight (1+1/10^12)
  rw [pulseArea,← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 16) (hf.intervalIntegrable 16 (pulseEnd c z x))] at ht
  linarith only [ht,(abs_le.mp (h.tiny_tail hu)).1]

end Patterns.Weighted.AxisFlow
