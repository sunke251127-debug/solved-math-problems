import Patterns.AxisFlowProfileFloor

/-!
# One-step contractions of both adjacent differences

One increment in the score multiplies each adjacent
difference by a factor at most (1−b)/(1+b), with b
equal to the current lower branch.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Set

variable {P K p r s j n i : ℕ} {u v x y a b z : ℝ}

theorem former_step (hy : y ∈ Icc (0:ℝ) 1) (hj : 1 ≤ j) :
    (1+upper j y)*(upper (j+1) y-lower j y) =
      (1-lower j y)*(upper j y-lower (j-1) y) := by
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  have ha := upper_pos hy (i+1)
  rw [left_difference hy (i+1),mul_div_cancel₀ _ (by positivity : 1+upper (i+1) y ≠ 0)]
  have hh : (1+lower i y)*lower (i+1) y = y + lower i y := by
    have := (lower_mem hy i).1
    rw [lower,step,mul_div_cancel₀ _ (by positivity)]
  rw [Nat.add_sub_cancel]
  linarith only [hh,paired hy (i+1)]

theorem latter_step (hy : y ∈ Icc (0:ℝ) 1) (j : ℕ) :
    (1+lower (j+1) y)*(upper (j+1) y-lower (j+2) y) =
      (1-upper (j+1) y)*(upper j y-lower (j+1) y) := by
  have ha := (lower_mem hy (j+1)).1
  rw [right_difference hy (j+1),mul_div_cancel₀ _ (by positivity : 1+lower (j+1) y ≠ 0)]
  have hh : (1+upper j y)*upper (j+1) y = y + upper j y := by
    have := upper_pos hy j
    rw [upper,step,mul_div_cancel₀ _ (by positivity)]
  linarith only [hh,paired hy (j+1)]

theorem contract_square (hx : 50 ≤ x) (hb : 0 ≤ b)
    (hh : 11/10 ≤ x*b) (hu : 0 ≤ u)
    (he : (1+b)*v ≤ (1-b)*u) :
    ((x+1)^2+2)*v ≤ x^2*u := by
  have ht : ((x+1)^2+2)*(1-b) ≤ x^2*(1+b) := by
    linarith only [hx,hb,hh,mul_le_mul_of_nonneg_left hh (show 0 ≤ x by linarith)]
  apply le_of_mul_le_mul_left _ (show 0 < 1+b by positivity)
  linarith only [mul_le_mul_of_nonneg_right ht hu,
    mul_le_mul_of_nonneg_left he (show 0 ≤ (x+1)^2+2 by positivity)]

end Patterns.Weighted.AxisFlow
