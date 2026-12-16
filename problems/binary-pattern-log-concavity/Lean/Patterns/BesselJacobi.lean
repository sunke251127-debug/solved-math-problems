import Patterns.BesselNormalize

/-! The first coefficient has a removable exceptional case. Separating
it avoids a division by zero at a = 1/2. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {a : ℝ}

theorem jacobi_zero (ha : 0 < a) : jacobi a 0 = 1/(4*(2*a+1)) := by
  rw [jacobi,bmass_step ha]
  have hu : coefB a ((0:ℕ)+2)=a*(2*a+1) := by unfold coefB; push_cast; ring
  rw [hu]
  norm_num [bmass,convolve,sum_range_succ,bessel]
  field_simp
  ring

theorem jacobi_succ (ha : 0 < a) (k : ℕ) :
    jacobi a (k+1) = ((k:ℝ)+2)*(2*a+k)/(4*(2*a+2*k+1)*(2*a+2*k+3)) := by
  have he : jacobi a (k+1) * (2*coefB a ((k+1:ℕ)+2)*bmass a (k+2)) =
      bmass a (k+1) := by
    have h₁ : 0 < coefA a ((k+1:ℕ)+2)*bmass a (k+1+2) := by
      rw [bmass_step ha]
      have h₂ : 0 < coefB a ((k+1:ℕ)+2) := by
        unfold coefB
        push_cast
        have hn := Nat.cast_nonneg (α := ℝ) k
        exact mul_pos (by linarith) (by linarith)
      exact mul_pos (mul_pos (by norm_num) h₂) (bmass_pos ha _)
    rw [← bmass_step ha (k+1),jacobi,div_mul_cancel₀ _ h₁.ne']
  have hp : 0 < (a+k)*((a+k+1)*bmass a (k+2)) :=
    mul_pos (by positivity) (mul_pos (by positivity) (bmass_pos ha _))
  rw [eq_div_iff (by positivity)]
  apply mul_right_cancel₀ hp.ne'
  have hh := bmass_step ha k
  unfold coefA coefB at he hh
  push_cast at he
  linarith only [hh,congrArg (fun x => 2*(a+k)*(2*a+2*k+1)*x) he]

theorem jacobi_first (ha : 0 < a) :
    jacobi a 1 - jacobi a 0 = (2*a-3)/(4*(2*a+1)*(2*a+3)) := by
  rw [jacobi_succ ha 0,jacobi_zero ha]
  push_cast
  field_simp
  ring

theorem jacobi_difference (ha : 0 < a) (k : ℕ) :
    jacobi a (k+2) - jacobi a (k+1) =
      (2*a-1)*(2*a-3)/(4*(2*a+2*k+1)*(2*a+2*k+3)*(2*a+2*k+5)) := by
  rw [jacobi_succ ha (k+1),jacobi_succ ha k]
  push_cast
  rw [show 2*a+2*((k:ℝ)+1)+1=2*a+2*k+3 by ring,
      show 2*a+2*((k:ℝ)+1)+3=2*a+2*k+5 by ring]
  field_simp
  ring

theorem jacobi_mono (ha : 3/2 ≤ a) : Monotone (jacobi a) := by
  have hp : 0 < a := by linarith
  have hh : 0 ≤ 2*a-3 := by linarith
  have ht : 0 < 2*a-1 := by linarith
  apply monotone_nat_of_le_succ
  rintro (_|k)
  · rw [← sub_nonneg,jacobi_first hp]
    positivity
  · rw [← sub_nonneg,jacobi_difference hp]
    positivity

end Patterns.Relative
