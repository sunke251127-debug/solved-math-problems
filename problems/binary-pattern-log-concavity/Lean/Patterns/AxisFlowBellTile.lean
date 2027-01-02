import Patterns.AxisFlowBellCubic

/-!
# The cubic error for the truncated geometric step

Each centered displacement is bounded by the
width. Sum its squared contribution before
estimating the third moment.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_tile_sum (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    (phaseShort p x t-1+↑(t^2*Density.variance p x/2:ℝ))*(Density.words p x:ℂ) =
      ∑ j ∈ range p, bellRem (phaseUnit (phaseLength p x j*t)) (phaseLength p x j*t)
        ((phaseLength p x j*t)^2)*(↑(x^(j+1)):ℂ) := by
  have hh : (∑ j ∈ range p, (↑((phaseLength p x j*t)^2/2:ℝ):ℂ)*(↑(x^(j+1)):ℂ)) =
      ↑(t^2*Density.variance p x/2:ℝ)*(Density.words p x:ℂ) := by
    have he : (∑ j ∈ range p, (phaseLength p x j*t)^2/2*x^(j+1)) =
        t^2*Density.variance p x/2*Density.words p x := by
      rw [show t^2*Density.variance p x/2*Density.words p x =
        t^2/2*(Density.variance p x*Density.words p x) by ring,← phase_square_sum hp hx hu,mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    exact_mod_cast he
  rw [add_mul,phase_short_diff hp hx hu,← hh,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [bellRem,add_mul,phaseRem]

theorem bell_tile (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hd : 0 < saddleLoss p x)
    (ht : 0 ≤ t) :
    ‖phaseShort p x t-1+↑(t^2*Density.variance p x/2:ℝ)‖ ≤
      ((p:ℝ)*t)*(t^2*Density.variance p x) := by
  have hw := Density.words_pos hp hx hu
  apply le_of_mul_le_mul_right _ hw
  rw [← Complex.norm_of_nonneg hw.le,← norm_mul,bell_tile_sum hp hx hu,Complex.norm_of_nonneg hw.le,
    mul_assoc ((p:ℝ)*t),mul_assoc (t^2),← phase_square_sum hp hx hu,mul_sum,mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro j hj
  have hh : |phaseLength p x j*t| ≤ (p:ℝ)*t := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (tile_length hp hx hu hd (mem_range.mp hj)) ht
  rw [norm_mul,Complex.norm_of_nonneg (pow_pos hx _).le]
  apply (mul_le_mul_of_nonneg_right (bell_scaled hh) (pow_pos hx (j+1)).le).trans
  linarith only [show 0 ≤ (p:ℝ)*t*(phaseLength p x j*t)^2*x^(j+1) by positivity]

end Patterns.Weighted.AxisFlow
