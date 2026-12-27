import Patterns.AxisFlowFourMass

/-!
# Accounting for the tail of the four-coordinate convolution

Split at the available extra slack. Bound each
remaining kernel coefficient by p³ and sum the
other factor with one more free coordinate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p q s t u v n i j k a b d : ℕ} {f g : Coeffs} {L U : ℝ}

local infixr:67 " ⊛ " => convolve

theorem four_tail (p r w v u : ℕ) :
    boxes p (r+1) (w+3) (v+u) ≤
    (∑ i ∈ range u, boxes p 0 3 i * boxes p r w (v+u-i)) +
    (p:ℝ)^3*boxes p (r+1) w v := by
  rw [four_kernel,convolve,show v+u+1=u+(v+1) by omega,sum_range_add]
  apply add_le_add le_rfl
  rw [boxes_sum,convolve,mul_sum]
  apply sum_le_sum
  intro i _
  rw [show v+u-(u+i)=v-i by omega]
  simp only [reservoir,one_mul]
  exact mul_le_mul_of_nonneg_right (four_upper _ _) (boxes_nn _ _ _ _)

theorem four_reserve (p r w v : ℕ) (h : 25*(v+r+1) ≤ 18*p*(r+1)) :
    (p:ℝ)^3*boxes p (r+1) w v ≤ 18/25*(p:ℝ)^4*boxes p r w v := by
  have he : 25*((v:ℝ)+r+1) ≤ 18*p*(r+1) := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg
      (show 0 ≤ (p:ℝ)^3 by positivity) (boxes_nn p r w v)),
    mul_le_mul_of_nonneg_left (prefix_bounds p r w v).2 (show 0 ≤ (p:ℝ)^3 by positivity)]

end Patterns.Weighted.AxisFlow
