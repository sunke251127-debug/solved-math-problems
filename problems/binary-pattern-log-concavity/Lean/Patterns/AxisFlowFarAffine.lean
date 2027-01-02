import Patterns.AxisFlowFarSigned

/-!
# Extending two readings to a signed level

The threshold enters linearly in the original
wave and in each separated branch. At levels in
[−2,1] the sum of the absolute coefficients of
the two endpoint readings is at most five.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_affine (hd : -2 ≤ d) (hu : d ≤ 1)
    (he : w=(1-d)*a+d*b) (ha : |a| ≤ g) (hb : |b| ≤ g) :
    |w| ≤ 5*g := by
  have hp := (abs_nonneg _).trans ha
  have ht : |d| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hd,hu]
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
    mul_le_mul ht hb (abs_nonneg _) (by norm_num),mul_le_mul_of_nonneg_right hd hp]

theorem far_branch_affine (c : Center) (z x t d : ℝ) (A B : ℂ) :
    (pulseBranch c z x (d+1/10^12) t A B).re =
      (1-d)*(pulseBranch c z x (0+1/10^12) t A B).re+
      d*(pulseBranch c z x (1+1/10^12) t A B).re := by
  rw [← Complex.re_ofReal_mul,← Complex.re_ofReal_mul,← Complex.add_re]
  apply congrArg Complex.re
  unfold pulseBranch pulseChange
  push_cast
  ring

theorem far_read_affine (c : Center) (z x u d : ℝ) :
    pulseRead c z x (d+1/10^12) u =
      (1-d)*pulseRead c z x (0+1/10^12) u+d*pulseRead c z x (1+1/10^12) u := by
  unfold pulseRead
  rw [← Complex.re_ofReal_mul,← Complex.re_ofReal_mul,← Complex.add_re]
  apply congrArg Complex.re
  dsimp only [pulseWave,pulseTile,pulsePoly]
  push_cast
  ring

theorem far_error_affine (c : Center) (z x t u H d : ℝ) (A B : ℂ) :
    (pulseBranch c z x (d+1/10^12) t A B).re-broadModel H d u =
      (1-d)*((pulseBranch c z x (0+1/10^12) t A B).re-broadModel H 0 u)+
      d*((pulseBranch c z x (1+1/10^12) t A B).re-broadModel H 1 u) := by
  rw [far_branch_affine]
  unfold broadModel
  ring

end Patterns.Weighted.AxisFlow
