import Patterns.AxisFlowCubicMark

/-!
# Dividing the mark by the total step weight

The normalized error bound is proportional to the
variance of the truncated step, including when that
variance is small.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

def cubicMark (p : ℕ) (x t : ℝ) := tileMark p x t/(Density.words p x:ℂ)

theorem cubic_mark_bound (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (hl : 0 < saddleLoss p x) (ht : 0 ≤ t) :
    ‖cubicError (cubicMark p x t) (Density.variance p x) (cubicTile p x) t‖ ≤
      (p:ℝ)^2*t^3/6*Density.variance p x := by
  have hw := Density.words_pos hp hx hu
  have he : cubicError (cubicMark p x t) (Density.variance p x) (cubicTile p x) t*
      (Density.words p x:ℂ) =
      cubicError (tileMark p x t) (tileWeight p x) (cubicTile p x*Density.words p x) t := by
    rw [cubicError,add_mul,sub_mul,cubicMark,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw.ne'),
      cubicError,tileWeight]
    push_cast
    ring
  apply le_of_mul_le_mul_right _ hw
  rw [← Complex.norm_of_nonneg hw.le,← norm_mul,he,Complex.norm_of_nonneg hw.le,
    mul_assoc,← phase_square_sum hp hx hu,mul_sum,cubic_mark_sum hp hx hu]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  exact cubic_mark_term (tile_length hp hx hu hl (mem_range.mp hj)) ht (pow_pos hx _).le

theorem cubic_second (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (hl : 0 < saddleLoss p x) (t : ℝ) :
    ‖cubicMark p x t-Complex.I*t*Density.variance p x‖ ≤ (p:ℝ)/2*t^2*Density.variance p x := by
  have hw := Density.words_pos hp hx hu
  apply le_of_mul_le_mul_right _ hw
  rw [← Complex.norm_of_nonneg hw.le,← norm_mul,sub_mul,cubicMark,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw.ne'),Complex.norm_of_nonneg hw.le,
    mul_assoc (Complex.I*t),← Complex.ofReal_mul,mul_assoc ((p:ℝ)/2*t^2)]
  exact tile_second hp hx hu hl t

end Patterns.Weighted.AxisFlow
