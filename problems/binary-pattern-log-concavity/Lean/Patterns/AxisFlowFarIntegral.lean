import Patterns.AxisFlowFarMajorant

/-!
# The signed tail integral

The tail integral has much smaller magnitude
than the positive lower bound for the center.
The exterior arc cost is measured in units of H.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarShort.signed_tail (h : FarShort P K c z x b) :
    |(∫ u in (10:ℝ)..pulseEnd c z x, pulseRead c z x (farLevel P K z+1/10^12) u)| ≤
      (Density.profile c.p x z+1)/10^8 := by
  let M := 6*(Density.profile c.p x z+1)
  have hh : 0 ≤ M := by unfold M; linarith only [h.band.height]
  have hv : 10 ≤ pulseEnd c z x := by linarith only [h.data.full]
  have hc : Continuous (fun u => M*broadCap u+5*farOutside c x) :=
    (continuous_const.mul broad_cap_continuous).add continuous_const
  have hm : (∫ u in (10:ℝ)..pulseEnd c z x, M*broadCap u+5*farOutside c x) ≤
      (Density.profile c.p x z+1)/10^8 := by
    have hi : IntervalIntegrable (fun u => M*broadCap u) volume 10 (pulseEnd c z x) :=
      (continuous_const.mul broad_cap_continuous).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul]
    have ht := mul_le_mul_of_nonneg_left (broad_integral hv) hh
    unfold M at ht ⊢
    linarith only [h.arcBand.outer_cost le_rfl h.band,far_outside_pos c x,h.band.height,ht]
  rw [← Real.norm_eq_abs]
  apply le_trans _ hm
  apply intervalIntegral.norm_integral_le_of_norm_le hv _
    (hc.intervalIntegrable 10 (pulseEnd c z x))
  apply Filter.Eventually.of_forall
  intro u ht
  rw [Real.norm_eq_abs]
  apply (h.abs_read (by linarith only [ht.1]) ht.2).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (broad_cap ht.1.le) hh) le_rfl

end Patterns.Weighted.AxisFlow
