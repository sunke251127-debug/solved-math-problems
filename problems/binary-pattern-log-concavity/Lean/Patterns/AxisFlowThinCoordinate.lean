import Patterns.AxisFlowThinFactor

/-!
# The two coordinates and the common leading factor

Only the centered root displacement incurs a
factor of the number of slots. The middle reading
is bounded with no such factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem thin_middle_eq (d : ArcSide) (c : Center) (z x t : ℝ) (A B : ℂ) :
    frameRead .mid .count d c z x t A B =
      bellLead c z x t A B*bellNeighbor c z x t A := by
  simp only [frameRead,framePower,frameAmp,WaveMode.level,WaveMode.step,WavePart.form,
    bellLead,bellFactor,bellFront,bellNeighbor,div_eq_mul_inv]
  ring

theorem thin_middle (d : ArcSide) (c : Center) (z x t : ℝ) (ha : ‖A‖ ≤ 1) (B : ℂ) :
    ‖frameRead .mid .count d c z x t A B‖ ≤ ‖bellLead c z x t A B‖ := by
  rw [thin_middle_eq,norm_mul,bellNeighbor,norm_mul,phase_norm_one,mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) ha

theorem thin_curvature (d : ArcSide) (c : Center) (z x t : ℝ) (ha : ‖A‖ ≤ 1) (B : ℂ) :
    ‖2*frameRead .curv .count d c z x t A B‖ ≤ ‖bellLead c z x t A B‖*(4*slotsAt c) := by
  have hh := bell_form_eq d c z x t 0 A B
  simp only [bellForm,Complex.ofReal_zero,zero_mul,sub_zero] at hh
  rw [hh,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_neg,norm_pow,bellDiff,norm_mul,Complex.norm_of_nonneg (saddle_scale_pos c).le,
    mul_pow,saddle_scale_sq,mul_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hn : ‖bellNeighbor c z x t A-1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [bellNeighbor,norm_mul,phase_norm_one,mul_one,norm_one]
    linarith only [ha]
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by norm_num)

end Patterns.Weighted.AxisFlow
