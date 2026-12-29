import Patterns.AxisFlowCircleChange

/-!
# Uniform estimates for one branch

The rough bound applies to either root. The
sharper bound uses proximity to one and the
exact relation between speed and variance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem PulseData.branch_bound (h : PulseData c z x b) (hr : ‖A^(slotsAt c-1)‖ ≤ v)
    (hd : pulseGain c.p x z/2 ≤ ‖A-B‖) (ha : ‖A‖ ≤ 1)
    (ht : ‖pulseChange (slotsAt c) (b+1/10^12)
      (A*phaseUnit (speed c.p z x*t))‖ ≤ w) :
    ‖pulseBranch c z x (b+1/10^12) t A B‖ ≤ v*2*w := by
  have hv := (norm_nonneg _).trans hr
  rw [pulseBranch,norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul hr (circle_amp c h.center.1.1 h.center.1.2 h.weight t ha hd)
    (norm_nonneg _) hv) ht (norm_nonneg _) (by positivity)

theorem PulseData.branch_rough (h : PulseData c z x b) (hr : ‖A^(slotsAt c-1)‖ ≤ v)
    (hd : pulseGain c.p x z/2 ≤ ‖A-B‖) (ha : ‖A‖ ≤ 1) (t : ℝ) :
    ‖pulseBranch c z x (b+1/10^12) t A B‖ ≤ v*2*(6*(slotsAt c:ℝ)) := by
  apply h.branch_bound hr hd ha
  apply circle_rough (by linarith only [h.size])
    (by linarith only [h.floor]) (by linarith only [h.ceiling])
  rwa [norm_mul,phase_norm_one,mul_one]

end Patterns.Weighted.AxisFlow
