import Patterns.AxisFlowTinyScale

/-!
# Second and third moments of the drift

The two roots enter with different weights. Preserve these
weights through the absolute moment estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_second (he : 0 < e) (p : ℕ) (x : ℝ) :
    (1-waveRatio e)*((e-1)*saddleLoss p x)^2+waveRatio e*(2*e*saddleLoss p x)^2 =
      (1+waveRatio e)*angleExtra p x e := by
  unfold waveRatio angleExtra
  field_simp
  ring

theorem tiny_first (hq : 0 ≤ q) (hw : q ≤ 1)
    (hs : (1-q)*a^2+q*b^2 = (1+q)*d) (hh : d ≤ 1/100) :
    (1-q)*|a|+q*|b| ≤ (1+q)/10 := by
  have ha := mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg (|a|-1/10))
  have hb := mul_nonneg hq (sq_nonneg (|b|-1/10))
  rw [sub_sq,sq_abs] at ha hb
  linarith only [ha,hb,hs,mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+q by positivity),hq]

theorem tiny_third (hq : 0 ≤ q) (hw : q ≤ 1)
    (hs : (1-q)*a^2+q*b^2 = (1+q)*d) (ha : |a| ≤ l) (hb : |b| ≤ l)
    (hl : l*d ≤ d+g/5) :
    (1-q)*|a|^3+q*|b|^3 ≤ (1+q)*(d+g/5) := by
  have hc (u : ℝ) (hu : |u| ≤ l) : |u|^3 ≤ l*u^2 := by
    rw [pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg u)
  linarith only [mul_le_mul_of_nonneg_left (hc a ha) (sub_nonneg.mpr hw),
    mul_le_mul_of_nonneg_left (hc b hb) hq,congrArg (fun v => l*v) hs,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+q by positivity)]

end Patterns.Weighted.AxisFlow
