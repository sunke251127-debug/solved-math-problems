import Patterns.AxisFlowCubicMoment

/-!
# Taylor expansion of the centered step mark

Each term uses its own centered length. After
multiplication by the mark, the last two powers of
the length are bounded by the square of p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

def cubicError (X : ℂ) (v k t : ℝ) :=
  X-Complex.I*t*(v:ℂ)+↑(k*t^2/2:ℝ)

theorem cubic_mark_sum (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    cubicError (tileMark p x t) (tileWeight p x) (cubicTile p x*Density.words p x) t =
      ∑ j ∈ range p, bellRem (phaseUnit (phaseLength p x j*t)) (phaseLength p x j*t)
        ((phaseLength p x j*t)^2)*(↑(phaseLength p x j*x^(j+1)):ℂ) := by
  have hh : (↑(cubicTile p x*Density.words p x*t^2/2:ℝ):ℂ) =
      ∑ j ∈ range p, (↑(phaseLength p x j^3*x^(j+1)*t^2/2:ℝ):ℂ) := by
    rw [← cubic_sum hp hx hu,sum_mul,sum_div]
    push_cast <;> rfl
  rw [cubicError,tile_mark_order hp hx hu,hh,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold bellRem phaseRem
  push_cast
  ring

theorem cubic_mark_term (hu : |u| ≤ a) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    ‖bellRem (phaseUnit (u*t)) (u*t) ((u*t)^2)*(↑(u*w):ℂ)‖ ≤
      a^2*t^3/6*(u^2*w) := by
  have hn : |u*t| ≤ a*t := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right hu ht
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hw]
  apply (mul_le_mul_of_nonneg_right (bell_scaled hn) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right hu
    (show 0 ≤ a*t^3*u^2*w from mul_nonneg
      (mul_nonneg (mul_nonneg ((abs_nonneg _).trans hu) (by positivity)) (sq_nonneg _)) hw)]

end Patterns.Weighted.AxisFlow
