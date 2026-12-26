import Patterns.BulkExponential
import Patterns.SwitchLaw

/-!
# The odd-column loss from a quadratic recurrence

The conjugate root occurs to an even power when the score is odd.
Dropping that nonnegative power gives a lower bound for the loss.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Real Weighted.Switch

def disc (t : ℝ) := √(1 + 4*t)
def large (t : ℝ) := (1 + disc t)/2
def small (t : ℝ) := (1 - disc t)/2

variable {t : ℝ}

theorem binet (ht : 0 ≤ t) (j : ℕ) :
    disc t * pol t j = large t ^ (j+1) - small t ^ (j+1) := by
  have hd : disc t ^ 2 = 1 + 4*t := sq_sqrt (by positivity)
  have hl : large t ^ 2 = large t + t := by unfold large; linarith only [hd]
  have hs : small t ^ 2 = small t + t := by unfold small; linarith only [hd]
  induction j using Nat.twoStepInduction with
  | zero => simp [pol,large,small]; ring
  | one => norm_num [pol,large,small]; ring
  | more j ih ih' =>
    rw [pol, mul_add, mul_left_comm (disc t) t, ih, ih',
      show j+2+1 = j+1+2 by omega,pow_add (large t) (j+1) 2,pow_add (small t) (j+1) 2,hl,hs]
    rw [pow_succ (large t) (j+1),pow_succ (small t) (j+1)]
    ring

theorem odd_lower (ht : 0 < t) {j : ℕ} (ho : j%2 = 1) :
    4*(t/(large t)^2)^(j+1) ≤ loss j t := by
  have hd : 0 < disc t := by unfold disc; positivity
  have hl : 0 < large t := by unfold large; positivity
  have hs : 0 ≤ small t ^ (j+1) := by
    rw [show j+1 = (j/2+1)*2 by omega,pow_mul]
    exact sq_nonneg _
  have hp := pol_pos ht.le j
  have hb : disc t * pol t j ≤ large t ^ (j+1) := by
    rw [binet ht.le]
    exact sub_le_self _ hs
  have hq := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,show disc t ^ 2 = 1+4*t from sq_sqrt (by positivity),
    ← pow_mul,mul_comm (j+1) 2,pow_mul] at hq
  rw [loss,div_pow,pow_succ t]
  field_simp
  linarith only [hq,sq_nonneg (pol t j)]

end Patterns.Density.Barrier
