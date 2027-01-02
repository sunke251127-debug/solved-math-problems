import Patterns.AxisFlowThinWeight

/-!
# A lower trial for the loss in the first odd column

Any sufficiently small positive trial ratio gives
a valid lower bound on the odd loss. The trial
used here is reciprocal affine in the share.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def thinRatio (e : ℝ) := 1/(1+19/10*e)

def thinPower (r : ℕ) (e : ℝ) := thinRatio e^(r-1)

theorem thin_pos (r : ℕ) (he : 0 < e) : 0 < thinPower r e := by
  unfold thinPower thinRatio
  positivity

theorem thin_loss (ho : j%2=1) (ha : 0 < t) (hl : t*(t+1) ≤ w) :
    4*ratioRoot t^(j+1) ≤ (1-ratioRoot t^(j+1))^2*loss j w := by
  have h : loss j (t*(t+1)) ≤ loss j w := by
    rcases hl.eq_or_lt with ht|ht
    · rw [ht]
    exact (loss_strict j (by omega) (by positivity) ht).le
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rw [mul_comm _ (loss _ _),trial_loss_eq ha ho]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (pow_nonneg (ratio_range ha).1.le _)

theorem thin_trial (he : 0 < e) (hu : e ≤ 1/100) (hl : 55/100 ≤ w*e^2) :
    (5/(7*e))*(5/(7*e)+1) ≤ w ∧ ratioRoot (5/(7*e))=1/(1+14/10*e) := by
  constructor
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos he)
    apply le_trans _ hl
    rw [show 5/(7*e)*(5/(7*e)+1)*e^2=5/49*(5+7*e) by field_simp; ring]
    linarith only [hu]
  rw [ratioRoot]
  field_simp
  ring

end Patterns.Weighted.AxisFlow
