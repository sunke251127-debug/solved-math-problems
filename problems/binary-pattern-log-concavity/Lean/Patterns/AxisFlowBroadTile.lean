import Patterns.AxisFlowBroadEven

/-!
# Both remainders of the truncated step

Use the midpoint bound for the mean. This dispenses
with a sign condition on the loss and includes all
positive widths in the estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_length (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hm : p ≤ m)
    (hj : j < p) : |phaseLength p x j| ≤ (m:ℝ) := by
  have ha : (p:ℝ) ≤ m := by exact_mod_cast hm
  have hb : (j:ℝ) ≤ p := by exact_mod_cast hj.le
  rw [phaseLength,abs_le]
  constructor <;> linarith only [ha,hb,Density.mean_nonneg hp hx hu,Density.mean_midpoint hp hx hu,
    Nat.cast_nonneg (α:=ℝ) j]

theorem broad_tile (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hm : p ≤ m)
    (ht : 0 ≤ t) :
    ‖phaseShort p x t-1+↑(t^2*Density.variance p x/2:ℝ)‖ ≤
      ((m:ℝ)*t)*(t^2*Density.variance p x) := by
  have hw := Density.words_pos hp hx hu
  apply le_of_mul_le_mul_right _ hw
  rw [← Complex.norm_of_nonneg hw.le,← norm_mul,bell_tile_sum hp hx hu,Complex.norm_of_nonneg hw.le,
    mul_assoc ((m:ℝ)*t),mul_assoc (t^2),← phase_square_sum hp hx hu,mul_sum,mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro j hj
  have hh : |phaseLength p x j*t| ≤ (m:ℝ)*t := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (broad_length hp hx hu hm (mem_range.mp hj)) ht
  rw [norm_mul,Complex.norm_of_nonneg (pow_pos hx _).le]
  apply (mul_le_mul_of_nonneg_right (bell_scaled hh) (pow_pos hx (j+1)).le).trans
  linarith only [show 0 ≤ (m:ℝ)*t*(phaseLength p x j*t)^2*x^(j+1) by positivity]

theorem broad_tile_real (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hm : p ≤ m)
    (ht : 0 ≤ t) :
    |(phaseShort p x t-1+↑(t^2*Density.variance p x/2:ℝ)).re| ≤
      ((m:ℝ)*t)^2/24*(t^2*Density.variance p x) := by
  have hw := Density.words_pos hp hx hu
  apply le_of_mul_le_mul_right _ hw
  conv_lhs => rhs; rw [← abs_of_pos hw]
  rw [← abs_mul,← broad_mul_re,bell_tile_sum hp hx hu,Complex.re_sum,
    mul_assoc (((m:ℝ)*t)^2/24),mul_assoc (t^2),← phase_square_sum hp hx hu,mul_sum,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro j hj
  have hh : |phaseLength p x j*t| ≤ (m:ℝ)*t := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (broad_length hp hx hu hm (mem_range.mp hj)) ht
  rw [broad_mul_re,abs_mul,abs_of_pos (pow_pos hx _)]
  apply (mul_le_mul_of_nonneg_right (broad_unit_real hh) (pow_pos hx (j+1)).le).trans
  exact le_of_eq (by ring)

end Patterns.Weighted.AxisFlow
