import Patterns.BesselRecurrence

/-! Normalize each tilted coefficient by the ordinary convolution.
This gives the symmetric three-term recurrence with a positive
coefficient sequence. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {a : ℝ}

def bmass (a : ℝ) := convolve (bessel a) (bessel a)

def tilted (a t : ℝ) (k : ℕ) := poly (bessel a) (bessel a) t k / bmass a k

def jacobi (a : ℝ) (k : ℕ) := bmass a k / (coefA a (k+2)*bmass a (k+2))

theorem bmass_pos (ha : 0 < a) (k : ℕ) : 0 < bmass a k :=
  positive_conv (bessel_pos ha) (bessel_pos ha) k

theorem bmass_step (ha : 0 < a) (k : ℕ) :
    coefA a (k+2)*bmass a (k+2) = 2*coefB a (k+2)*bmass a (k+1) := by
  simpa [bmass,poly,show (1:ℝ)+1=2 by norm_num,mul_comm (coefB a (k+2)) 2]
    using bessel_recurrence ha 1 k

private theorem coefA_pos (ha : 0 < a) (k : ℕ) : 0 < coefA a (k+2) := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  unfold coefA
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

theorem jacobi_pos (ha : 0 < a) (k : ℕ) : 0 < jacobi a k :=
  div_pos (bmass_pos ha _) (mul_pos (coefA_pos ha _) (bmass_pos ha _))

theorem tilted_zero (a t : ℝ) : tilted a t 0=1 := by
  simp [tilted,poly,bmass,convolve,bessel]

theorem tilted_one (ha : 0 < a) (t : ℝ) : tilted a t 1=(1+t)/2 := by
  norm_num [tilted,poly,bmass,convolve,sum_range_succ,bessel]
  field_simp
  ring

theorem tilted_recurrence (ha : 0 < a) (t : ℝ) (k : ℕ) :
    tilted a t (k+2) =
      (1+t)/2 * tilted a t (k+1) - jacobi a k*(1-t)^2*tilted a t k := by
  have hp (i : ℕ) : poly (bessel a) (bessel a) t i=tilted a t i*bmass a i :=
    (div_mul_cancel₀ _ (bmass_pos ha i).ne').symm
  have he : jacobi a k * (coefA a (k+2)*bmass a (k+2)) = bmass a k :=
    div_mul_cancel₀ _ (mul_pos (coefA_pos ha k) (bmass_pos ha _)).ne'
  have hh := bessel_recurrence ha t k
  simp only [hp] at hh
  apply mul_right_cancel₀ (mul_pos (coefA_pos ha k) (bmass_pos ha (k+2))).ne'
  linarith only [hh,congrArg (fun x : ℝ => x*((1+t)/2*tilted a t (k+1))) (bmass_step ha k),
    congrArg (fun x : ℝ => x*((1-t)^2*tilted a t k)) he]

theorem bessel_tilt_iff (ha : 0 < a) (k : ℕ) :
    Test (bessel a) (bessel a) k (ratio (bmass a) k) ↔
      ∀ t : ℝ, 0 < t → tilted a t k*tilted a t (k+2) ≤ tilted a t (k+1)^2 := by
  unfold Test
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  have h₀ := bmass_pos ha k
  have h₁ := bmass_pos ha (k+1)
  have h₂ := bmass_pos ha (k+2)
  unfold tilted ratio
  field_simp

end Patterns.Relative
