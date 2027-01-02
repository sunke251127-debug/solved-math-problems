import Patterns.AxisFlowBroadProducts

/-!
# The two drifts and their second moments

A bound on the absolute loss suffices for both
shifts. The weighted sum of the quadratic terms
recovers the spread exactly.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_shifts (he : 0 < e) (hf : e < 1) (hd : |d| ≤ (m:ℝ)/2) (ht : 0 ≤ t) :
    |(e-1)*d*t| ≤ (m:ℝ)*t ∧ |2*e*d*t| ≤ (m:ℝ)*t := by
  have hm := mul_le_of_le_one_left (abs_nonneg d) hf.le
  rw [abs_mul _ t,abs_mul _ t,abs_mul,abs_mul,
    abs_of_nonneg ht,abs_of_nonpos (sub_nonpos.mpr hf.le),
    abs_of_nonneg (by positivity : 0 ≤ 2*e)]
  constructor <;> exact mul_le_mul_of_nonneg_right
    (by linarith only [hd,hm,mul_nonneg he.le (abs_nonneg d),abs_nonneg d]) ht

theorem broad_phase_sum (he : 0 < e) (p : ℕ) (x t : ℝ) :
    (1-waveRatio e)*(t^2*phaseVar x+t^2*Density.variance p x+((e-1)*saddleLoss p x*t)^2)+
      waveRatio e*(t^2*phaseVar x+t^2*phaseVar x+(2*e*saddleLoss p x*t)^2) =
        (1+waveRatio e)*(t^2*Density.spread p x e) := by
  linarith only [congrArg (fun v => t^2*v) (phase_variance he p x)]

theorem broad_average (he : 0 < e) (hf : e < 1)
    (hg : BroadCentered (phaseGeo x t) d (t^2*phaseVar x))
    (hj : BroadCentered (phaseShort p x t) d (t^2*Density.variance p x))
    (ha : |(e-1)*saddleLoss p x*t| ≤ d) (hb : |2*e*saddleLoss p x*t| ≤ d) (hl : d ≤ 1) :
    let w := (1+waveRatio e)*(t^2*Density.spread p x e)
    let R := phaseLinear p x e t+phaseConstant p x e t-1+↑(w/2:ℝ)
    ‖R‖ ≤ 2*d*w ∧ |R.re| ≤ 4*d^2*w := by
  obtain ⟨hw,hq⟩ := wave_ratio_range he hf
  have hz : (1-waveRatio e)*((e-1)*saddleLoss p x*t)+waveRatio e*(2*e*saddleLoss p x*t)=0 := by
    linarith only [congrArg (fun v => v*t) (phase_drift_zero he (saddleLoss p x))]
  have hc := bell_average (sub_pos.mpr hq).le hw.le (by ring) hz
    (hg.turn hj ha hl) (hg.turn hg hb hl)
  have hr := broad_real_average (sub_pos.mpr hq).le hw.le (by ring) hz
    (hg.turn_real hj ha hl) (hg.turn_real hg hb hl)
  rw [broad_phase_sum he] at hc hr
  exact ⟨hc,hr⟩

end Patterns.Weighted.AxisFlow
