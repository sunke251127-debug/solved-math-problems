import Patterns.FourLead
import Patterns.FourMass

/-! Uniform two-term lower bound for odd delays at least three. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

namespace Law
variable (w : Law)

def slope : ℝ := if w.e then 10 else 5

theorem seed_lead : 3*w.z ≤ w.lead 3 := by
  rw [w.lead_step 1,w.lead_step 0,lead_one,lead_zero]
  linarith only [w.hz']

theorem seed_next : w.slope*w.z ≤ w.next 3 := by
  rw [w.next_step 1,w.next_step 0,w.lead_step 0,next_zero,next_one,lead_zero,lead_one]
  cases he : w.e <;> norm_num [slope,he]
  · linarith only [w.hz']
  · nlinarith only [w.hz',sq_nonneg (1-w.z)]

theorem slope_bound (q : ℝ) (hq : 0 ≤ q) (i : ℕ) (hi : 1 ≤ i) :
    ((2*i+1:ℕ):ℝ)*w.z^i*(3+w.slope*q) ≤ 3*(w.lead (2*i+1)+q*w.next (2*i+1)) := by
  induction i,hi using Nat.le_induction with
  | base =>
    norm_num
    linarith only [w.seed_lead,mul_le_mul_of_nonneg_left w.seed_next hq]
  | succ i hi ih =>
    have hp : (0:ℝ) ≤ w.slope := by unfold slope; split <;> norm_num
    have hz := w.hz
    have hm : ((2*i+1+2:ℕ):ℝ)*w.z ≤ ((2*i+1:ℕ):ℝ)*(1+w.z) := by
      have hh : (1:ℝ) ≤ i := by exact_mod_cast hi
      push_cast
      linarith only [hh,w.hz']
    rw [show 2*(i+1)+1=2*i+1+2 by omega,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hm
      (show 0 ≤ w.z^i*(3+w.slope*q) by positivity),
      mul_le_mul_of_nonneg_left ih (show 0 ≤ 1+w.z by positivity),
      w.lead_growth (2*i+1),mul_le_mul_of_nonneg_left (w.next_growth (2*i+1)) hq]

theorem two_term (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (j : ℕ) (hj : Odd j) (hj' : 3 ≤ j) :
    w.charge j * (j:ℝ)^2*(3+10*q)^2 ≤ 27*(w.lead j+q*w.next j)^2 := by
  obtain ⟨i,rfl⟩ := hj
  have hh := w.slope_bound q hq i (by omega)
  have hz := w.hz
  have hp : (0:ℝ) ≤ w.slope := by unfold slope; split <;> norm_num
  have ht := pow_le_pow_left₀ (by positivity) hh 2
  have hc : w.z*(if w.e then 3-w.z else 1)*(3+10*q)^2 ≤ 3*(3+w.slope*q)^2 := by
    cases he : w.e <;> norm_num [slope,he]
    · nlinarith only [hq,mul_le_mul_of_nonneg_left hq' hq,
        mul_le_mul_of_nonneg_right w.hz' (sq_nonneg (3+10*q))]
    · exact mul_le_mul_of_nonneg_right (by nlinarith only [w.hz',sq_nonneg w.z]) (sq_nonneg _)
  rw [charge,pow_succ w.z,pow_mul']
  linarith only [ht,mul_le_mul_of_nonneg_left hc (sq_nonneg (((2*i+1:ℕ):ℝ)*w.z^i))]

end Law

end Patterns.Four
