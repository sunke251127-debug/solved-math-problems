import Patterns.AxisFlowPathPairsSine

/-!
# The ordered roots of the path polynomial

Only the angles strictly below half a turn of the sine recurrence are needed.
Their squared cosine parameters are positive and strictly decreasing.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial PathSpectrum Real

variable {n m a b i j k d r : ℕ} {u v x y : ℝ} {P Q : ℝ[X]}

namespace PathPairs

theorem value_pos (hi : 1 ≤ i) (hu : i ≤ n/2) : 0 < value n i :=
  sq_pos_of_pos (mul_pos (by norm_num) (cos_pos hi hu))

theorem root (hi : 1 ≤ i) (hu : i ≤ n/2) :
    eval (-(1/value n i)) (path n)=0 := by
  have hf := formula (cos_pos hi hu) n
  rw [show ((n:ℝ)+1)*angle n i=i*π by unfold angle; field_simp,sin_nat_mul_pi] at hf
  have hs : 0 < sin (angle n i) := sin_pos_of_pos_of_lt_pi (angle_pos hi n)
    (by linarith only [angle_half hu,pi_pos])
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hs.ne')).resolve_right
    (pow_ne_zero _ (mul_pos (by norm_num) (cos_pos hi hu)).ne')

theorem decrease (hi : 1 ≤ i) (hij : i < j) (hu : j ≤ n/2) :
    value n j < value n i := by
  have hh : angle n i < angle n j := by
    apply div_lt_div_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) pi_pos
  have ha := cos_lt_cos_of_nonneg_of_le_pi (angle_pos hi n).le
    (by linarith only [angle_half hu,pi_pos]) hh
  exact sq_lt_sq' (by linarith only [cos_pos (by omega : 1 ≤ j) hu,ha])
    (by linarith only [ha])

end PathPairs

end Patterns.Weighted.AxisFlow
