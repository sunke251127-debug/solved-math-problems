import Patterns.AxisBandOdd
import Patterns.BulkRate

/-!
# An exact derivative for the column polynomial

Differentiate the two-step recurrence. Consecutive column
values determine the answer, so differentiating the Binet
radicals is unnecessary.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Switch Density.Barrier

variable {j : ℕ} {t : ℝ}

def velocity (j : ℕ) (t : ℝ) :=
  ((((j:ℝ)+1)+2*j*t)*pol t j - (j+1:ℝ)*pol t (j+1))/((1+4*t)*t)

theorem velocity_step (ht : 0 < t) (j : ℕ) :
    velocity (j+2) t = velocity (j+1) t + (1 * pol t j + t * velocity j t) := by
  unfold velocity
  simp only [pol]
  push_cast
  field_simp
  ring

theorem pol_deriv (ht : 0 < t) (j : ℕ) :
    HasDerivAt (fun y => pol y j) (velocity j t) t := by
  induction j using Nat.twoStepInduction with
  | zero => simpa [velocity,pol] using hasDerivAt_const t (1:ℝ)
  | one =>
    have he : velocity 1 t = 0 := by
      unfold velocity
      apply (div_eq_zero_iff).mpr
      left
      norm_num [pol]
      ring
    rw [he]
    exact hasDerivAt_const t (1:ℝ)
  | more j ih ih' =>
    rw [velocity_step ht]
    exact ih'.add ((hasDerivAt_id' t).mul ih)

theorem disc_bound (ht : 0 < t) (ho : j%2=1) :
    disc t * pol t j ≤ 2 * pol t (j+1) - pol t j := by
  have hd : 0 < disc t := by unfold disc; positivity
  have hs : 0 ≤ small t ^ (j+1) := by
    rw [show j+1 = (j/2+1)*2 by omega,pow_mul]
    exact sq_nonneg _
  have hb := binet ht.le (j+1)
  rw [pow_succ (large t) (j+1),pow_succ (small t) (j+1),
    show large t ^ (j+1) * large t = large t ^ (j+1) * ((1+disc t)/2) by rfl,
    show small t ^ (j+1) * small t = small t ^ (j+1) * ((1-disc t)/2) by rfl] at hb
  apply le_of_mul_le_mul_left _ hd
  linarith only [hb,binet ht.le j,mul_nonneg hd.le hs,
    congrArg (fun a : ℝ => disc t * a) (binet ht.le j)]

end Patterns.Weighted.AxisPressure
