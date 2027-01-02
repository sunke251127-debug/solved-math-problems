import Patterns.AxisFlowFourTail

/-!
# Keeping the common part of two convolutions

The larger slack v pays for at most 51/25 as many
coordinates. Every displacement through u has a
termwise comparison with unit cost.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s r q w t v d u : ℕ}

theorem four_compare (hp : 1 ≤ p) (q : ℕ)
    (hs : 25*(r+w) ≤ 51*s) (hv : 51*t+26*u ≤ 25*v) (hd : d ≤ u) :
    boxes p r w (v+d)*boxes p s q t ≤ boxes p s q (t+d)*boxes p r w v := by
  have he : ∀ a : ℕ, a < d → ((r:ℝ)+w)*(t+a+1) ≤
      ((v:ℝ)+a+1)*s + 0*(v+a+1)*(t+a+1) := by
    intro a ha
    have h₁ : 25*((r:ℝ)+w) ≤ 51*s := by exact_mod_cast hs
    have h₂ : 51*((t:ℝ)+a+1) ≤ 25*(v+a+1) := by
      exact_mod_cast (show 51*(t+a+1) ≤ 25*(v+a+1) by omega)
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (t:ℝ)+a+1 by positivity),
      mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) s)]
  simpa only [add_zero,one_pow,one_mul,mul_comm (boxes p r w v)] using
    boxes_compare hp q (show (0:ℝ) ≤ 0 from le_rfl) he

theorem four_common (hp : 1 ≤ p) (q : ℕ) (hs : 25*(r+w) ≤ 51*s)
    (hv : 51*t+26*u ≤ 25*v) :
    (∑ i ∈ range u, boxes p 0 3 i * boxes p r w (v+u-i))*boxes p s q t ≤
    boxes p (s+1) (q+3) (t+u)*boxes p r w v := by
  rw [sum_mul,four_kernel,Conv.convolve,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono
    (by omega : u ≤ t+u+1)) (fun i _ _ =>
      mul_nonneg (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _)) (boxes_nn _ _ _ _)))
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  rw [show v+u-i=v+(u-i) by omega,show t+u-i=t+(u-i) by omega,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (four_compare hp q hs hv (Nat.sub_le u i)) (boxes_nn _ _ _ _)

end Patterns.Weighted.AxisFlow
