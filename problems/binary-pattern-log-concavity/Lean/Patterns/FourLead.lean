import Patterns.FourTile

/-! At the two least delays the full recurrence becomes triangular.
Two more rows increase both coefficients by at least a factor 1+z. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

namespace Law
variable (w : Law)

def lead (j : ℕ) := w.tile (j+w.e.toNat) j
def next (j : ℕ) := w.tile (j+w.e.toNat) (j+1)

theorem lead_zero : w.lead 0=1 := by cases he : w.e <;> norm_num [lead,he,tile]

theorem lead_one : w.lead 1=1 := by
  cases he : w.e <;> norm_num [lead,he,tile,advance_full,blend,shift]

theorem next_zero : w.next 0=(w.e.toNat:ℝ) := by cases he : w.e <;> norm_num [next,he,tile]

theorem next_one : w.next 1=1+w.e.toNat*(1+w.z) := by
  cases he : w.e <;> norm_num [next,he,tile,advance_full,blend,shift]
  ring

theorem lead_step (j : ℕ) : w.lead (j+2)=w.lead (j+1)+w.z*w.lead j := by
  unfold lead
  rw [show j+2+w.e.toNat=j+w.e.toNat+2 by omega,tile,advance_full]
  simp only [blend,shift,Pi.add_apply,show j+1+w.e.toNat=j+w.e.toNat+1 by omega]
  rw [w.off (show j < j+w.e.toNat+1-w.e.toNat ∨ 2*(j+w.e.toNat+1)<j by omega)]
  ring

theorem next_step (j : ℕ) :
    w.next (j+2)=w.next (j+1)+w.lead (j+1)+w.z*w.next j := by
  unfold next lead
  rw [show j+2+w.e.toNat=j+w.e.toNat+2 by omega,tile,advance_full]
  simp only [blend,shift,Pi.add_apply,show j+1+w.e.toNat=j+w.e.toNat+1 by omega]
  ring

theorem lead_nn (j : ℕ) : 0 ≤ w.lead j := w.tile_nn _ _
theorem next_nn (j : ℕ) : 0 ≤ w.next j := w.tile_nn _ _

theorem lead_mono (j : ℕ) : w.lead j ≤ w.lead (j+1) := by
  cases j with
  | zero => simp [lead_zero,lead_one]
  | succ j =>
    rw [w.lead_step j]
    exact le_add_of_nonneg_right (mul_nonneg w.hz (w.lead_nn j))

theorem next_mono (j : ℕ) : w.next j ≤ w.next (j+1) := by
  cases j with
  | zero =>
    rw [next_zero,next_one]
    nlinarith only [mul_nonneg (Nat.cast_nonneg w.e.toNat) w.hz]
  | succ j =>
    rw [w.next_step j]
    linarith only [w.lead_nn (j+1),mul_nonneg w.hz (w.next_nn j)]

theorem lead_ge (j : ℕ) : 1 ≤ w.lead j := by
  induction j with
  | zero => exact w.lead_zero.ge
  | succ j ih => exact ih.trans (w.lead_mono _)

theorem lead_growth (j : ℕ) : (1+w.z)*w.lead j ≤ w.lead (j+2) := by
  rw [lead_step]
  linarith only [w.lead_mono j]

theorem next_growth (j : ℕ) : (1+w.z)*w.next j ≤ w.next (j+2) := by
  rw [next_step]
  linarith only [w.next_mono j,w.lead_nn (j+1)]

end Law

end Patterns.Four
