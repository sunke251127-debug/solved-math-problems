import Patterns.AxisFlowMarkTile

/-!
# The marked step to second order

The initial derivative is the variance, times
the ordinary mass. One further power of the length
is bounded by the width before summing.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

def tileWeight (p : ℕ) (x : ℝ) := Density.variance p x*Density.words p x

theorem tile_mark_order (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    tileMark p x t-Complex.I*t*tileWeight p x =
      ∑ i ∈ range p, phaseRem (phaseLength p x i) t*(↑(phaseLength p x i*x^(i+1)):ℂ) := by
  have ht : (∑ i ∈ range p, (↑(phaseLength p x i^2*x^(i+1)):ℂ))=tileWeight p x :=
    by unfold tileWeight; exact_mod_cast phase_square_sum hp hx hu
  rw [tile_zero hp hx hu,← ht,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold phaseRem
  push_cast
  ring

theorem tile_first (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    ‖tileMark p x t‖ ≤ |t| * tileWeight p x := by
  rw [tile_zero hp hx hu,tileWeight,← phase_square_sum hp hx hu,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hx _)]
  apply (mul_le_mul_of_nonneg_right (phase_unit_le _) (by positivity)).trans
  rw [abs_mul,← sq_abs (phaseLength p x i)]
  exact le_of_eq (by ring)

theorem tile_second (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (hd : 0 < saddleLoss p x) (t : ℝ) :
    ‖tileMark p x t-Complex.I*t*tileWeight p x‖ ≤ (p:ℝ)/2*t^2*tileWeight p x := by
  rw [tile_mark_order hp hx hu,tileWeight,← phase_square_sum hp hx hu,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hx _),phaseRem]
  apply (mul_le_mul_of_nonneg_right (phase_quad _) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left (tile_length hp hx hu hd (mem_range.mp hi))
    (by positivity : 0 ≤ (phaseLength p x i*t)^2*x^(i+1))]

end Patterns.Weighted.AxisFlow
