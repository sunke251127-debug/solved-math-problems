import Patterns.AxisFlowBroadProject

/-!
# A single Gaussian comparison step

Subtract the Gaussian residual from the equation for
the root. The resulting real error is bounded by ten
times the variance times the squared phase scale.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_single (hv : 0 ≤ v) (hd : 0 ≤ d) (hl : d ≤ 1/20) (hs : v ≤ 9/4*d^2)
    (ha : ‖A-1+↑(v/2:ℝ)‖ ≤ 8/3*d*v) (hb : |(A-1+↑(v/2:ℝ)).re| ≤ 9*d^2*v) :
    ‖A-(Real.exp (-(v/2)):ℂ)‖ ≤ 3*d*v ∧
      |(A-(Real.exp (-(v/2)):ℂ)).re| ≤ 10*d^2*v := by
  have he : A-(Real.exp (-(v/2)):ℂ) =
      (A-1+↑(v/2:ℝ))-((Real.exp (-(v/2)):ℂ)-1+↑(v/2:ℝ)) := by ring
  rw [he]
  constructor
  · apply (norm_sub_le _ _).trans
    have hh : v ≤ d := by linarith only [hs,mul_le_mul_of_nonneg_right hl hd,hd]
    linarith only [ha,bell_exp hv,mul_le_mul_of_nonneg_right hh hv,mul_nonneg hd hv]
  rw [Complex.sub_re]
  apply (abs_sub_le _ 0 _).trans
  rw [sub_zero,zero_sub,abs_neg]
  linarith only [hb,(Complex.abs_re_le_norm _).trans (bell_exp hv),
    mul_le_mul_of_nonneg_right hs hv,mul_nonneg (sq_nonneg d) hv]

end Patterns.Weighted.AxisFlow
