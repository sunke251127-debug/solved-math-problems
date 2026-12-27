import Patterns.AxisFlowEllipseOutside

/-!
# The ordinary step stays in a sector

After rotation every possible angle lies between
plus and minus half the width times the argument.
Use the real part of the average before taking its norm.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem branch_angle (hi : i < p) (t : ℝ) :
    |ellipseAngle p t i| ≤ (p:ℝ)*|t|/2 := by
  have hh : (i:ℝ)+1 ≤ p := by exact_mod_cast hi
  have ha : |(p:ℝ)/2-(i+1)| ≤ (p:ℝ)/2 := by
    rw [abs_le]
    constructor <;> linarith only [hh,Nat.cast_nonneg (α:=ℝ) i]
  rw [ellipseAngle,abs_mul]
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg t)).trans_eq (by ring)

theorem branch_real (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    1-((p:ℝ)*|t|/2)^2/2 ≤ (ellipseStep p x t).re := by
  apply le_of_mul_le_mul_left _ (Density.words_pos hp hx hu)
  rw [← ellipse_real_sum hp hx hu,← phase_sum hx hu,sum_mul]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := pow_le_pow_left₀ (abs_nonneg _) (branch_angle (mem_range.mp hi) t) 2
  rw [sq_abs] at hh
  exact le_trans (by linarith only [hh]) (Real.one_sub_sq_div_two_le_cos (x:=ellipseAngle p t i))

theorem branch_one (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    ‖ellipseStep p x t‖ ≤ 1 := by
  have hw := Density.words_pos hp hx hu
  rw [ellipseStep,ellipseTurn,norm_mul,phase_norm_one,mul_one,norm_div,
    Complex.norm_of_nonneg hw.le,div_le_one hw]
  exact wave_steps_norm p hu (arc_norm hx.le t)

theorem branch_delta (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    ‖ellipseStep p x t-1‖ ≤ (p:ℝ)*|t|/2 := by
  have hh := pow_le_one₀ (norm_nonneg _) (branch_one hp hx hu t) (n:=2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [ellipse_norm,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
  rw [ellipse_norm] at hh
  linarith only [hh,branch_real hp hx hu t]

theorem branch_sector (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hl : (p:ℝ)*|t| ≤ 2) :
    1/2 ≤ (ellipseStep p x t).re := by
  linarith only [branch_real hp hx hu t,pow_le_pow_left₀ (by positivity) hl 2]

end Patterns.Weighted.AxisFlow
