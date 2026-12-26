import Patterns.AxisFailure

/-!
# Two explicit quartics for the third score

Only parameters one and two can have a finite first-order endpoint
at this score. The polynomials use the original activity z.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open Axis

def small (z : ℝ) := 3 + 16*z + 30*z^2 + 10*z^3 - 4*z^4

def double (z : ℝ) := 512 + 704*z + 336*z^2 + 38*z^3 - z^4

variable {z y : ℝ}

private theorem ratios (hy : 0 ≤ y) :
    upper 3 y = (y^2+6*y+1)/(4*(y+1)) ∧
    lower 4 y = y*(y^2+10*y+5)/(5*y^2+10*y+1) ∧
    lower 2 y = y*(y+3)/(3*y+1) := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [lower,upper,step] <;> field_simp <;> ring

theorem first_one (hz : 0 ≤ z) :
    firstCoeff 1 3 z = small z / ((z+1)*(2*z+1)*(z^2+3*z+1)) := by
  obtain ⟨h₁,h₂,h₃⟩ := ratios (coord_pos (by decide : 1 ≤ 1) hz).le
  rw [firstCoeff,profile,h₁,h₂,h₃]
  norm_num [coord,small]
  field_simp
  ring

theorem first_two (hz : 0 ≤ z) :
    firstCoeff 2 3 z = double z / ((z+2)*(z+4)*(z^2+12*z+16)) := by
  obtain ⟨h₁,h₂,h₃⟩ := ratios (coord_pos (by decide : 1 ≤ 2) hz).le
  rw [firstCoeff,profile,h₁,h₂,h₃]
  norm_num [coord,double]
  field_simp
  ring

theorem small_iff (hz : 0 ≤ z) : 0 ≤ firstCoeff 1 3 z ↔ 0 ≤ small z := by
  rw [first_one hz,le_div_iff₀ (by positivity),zero_mul]

theorem double_iff (hz : 0 ≤ z) : 0 ≤ firstCoeff 2 3 z ↔ 0 ≤ double z := by
  rw [first_two hz,le_div_iff₀ (by positivity),zero_mul]

theorem small_bound (hz : 0 ≤ z) (h : 0 ≤ small z) : z ≤ 9/2 := by
  have hc : firstCoeff 1 3 (9/2) < 0 := by
    rw [first_one (by norm_num)]
    norm_num [small]
  by_contra! ht
  exact ((small_iff hz).mpr h).not_gt
    ((coeff_strict (by decide) (by decide) (by norm_num) hz ht).trans hc)

theorem double_bound (hz : 0 ≤ z) (h : 0 ≤ double z) : z ≤ 50 := by
  have hc : firstCoeff 2 3 50 < 0 := by
    rw [first_two (by norm_num)]
    norm_num [double]
  by_contra! ht
  exact ((double_iff hz).mpr h).not_gt
    ((coeff_strict (by decide) (by decide) (by norm_num) hz ht).trans hc)

end Patterns.Weighted.ScoreThree
