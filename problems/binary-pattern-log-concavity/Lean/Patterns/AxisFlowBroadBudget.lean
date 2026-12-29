import Patterns.AxisFlowBroadTail

/-!
# A necessary central integral bound for compact candidates

The outer integral has absolute value at most one
billionth of the height. Negativity therefore forces
a matching strict upper bound on the central part.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem CompactBand.tail (h : CompactBand c z x m) :
    |(∫ u in (10:ℝ)..pulseEnd c z x, pulseRead c z x (1+1/10^12) u)| ≤
      Density.profile c.p x z/10^9 := by
  have hh := zero_le_one.trans h.scan.height
  have hv : 10 ≤ pulseEnd c z x := by linarith only [h.scan.data.full]
  have hc : Continuous (fun u => Density.profile c.p x z*broadCap u+broadWaste c) :=
    (continuous_const.mul broad_cap_continuous).add continuous_const
  have hm : (∫ u in (10:ℝ)..pulseEnd c z x, Density.profile c.p x z*broadCap u+broadWaste c) ≤
      Density.profile c.p x z/10^9 := by
    have hi : IntervalIntegrable (fun u => Density.profile c.p x z*broadCap u)
        volume 10 (pulseEnd c z x) :=
      (continuous_const.mul broad_cap_continuous).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul]
    linarith only [h.waste,broad_waste_pos c,h.scan.height,
      mul_le_mul_of_nonneg_left (broad_integral hv) hh]
  rw [← Real.norm_eq_abs]
  apply le_trans _ hm
  apply intervalIntegral.norm_integral_le_of_norm_le hv _
    (hc.intervalIntegrable 10 (pulseEnd c z x))
  apply Filter.Eventually.of_forall
  intro u ht
  rw [Real.norm_eq_abs]
  apply (h.read (by linarith only [ht.1]) ht.2).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (broad_cap ht.1.le) hh) le_rfl

theorem CompactScan.center_budget (h : CompactScan c z x) :
    (∫ u in (0:ℝ)..10, pulseRead c z x (1+1/10^12) u) < Density.profile c.p x z/10^9 := by
  obtain ⟨m,hm⟩ := h.band
  have ht := h.area
  have hf := h.center.pulse_read_cont h.data.weight (1+1/10^12)
  rw [pulseArea,← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 10) (hf.intervalIntegrable 10 (pulseEnd c z x))] at ht
  linarith only [ht,(abs_le.mp hm.tail).1]

end Patterns.Weighted.AxisFlow
