import Patterns.AxisFlowShortExp
import Patterns.AxisFlowShortUnit

/-!
# An activity-dependent lower bound on length

At a possible violation or equality the binomial
comparison forces a strictly positive lower limit
on length, logarithmic in the rescaled activity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {Z : ℝ} {P K p n k i j r s t : ℕ} {c : Center} {x z e : ℝ}

def lengthFloor (c : Center) (t : ℕ) (z : ℝ) : Prop :=
  (↑(c.p-t) : ℝ)*(2*(c.k:ℝ)-2) <
    (c.n:ℝ)*Real.log (charge c.k (z/(t.choose 2:ℝ)))

theorem floor_of_le (ht : 2 ≤ t) (hp : t ≤ c.p) (hk : 2 ≤ c.k) (hz : 0 ≤ z)
    (hg : c.gap z ≤ reference P K z) : lengthFloor c t z := by
  have h : c.three := by
    by_contra hh
    exact hg.not_gt (c.strict_of_not_three hz (by omega) hh)
  have hv : 2*(c.k:ℝ) ≤ c.n := by
    unfold Center.three at h
    exact_mod_cast (show 2*c.k ≤ c.n by omega)
  have hn : 0 < (c.n:ℝ) := by exact_mod_cast (show 0 < c.n from c.hn)
  have hk' : (2:ℝ) ≤ c.k := by exact_mod_cast hk
  let x := (2*(c.k:ℝ)-2)/c.n
  have hx : 0 ≤ x := div_nonneg (by linarith only [hk']) hn.le
  have hu : x ≤ 1 := (div_le_one hn).mpr (by linarith only [hv])
  have he : (c.n:ℝ)*x = 2*(c.k:ℝ)-2 := mul_div_cancel₀ _ hn.ne'
  have hh : (↑(c.p-t) : ℝ)*x < Real.log (charge c.k (z/(t.choose 2:ℝ))) := by
    apply charge_log hx hu (by positivity)
    intro hl
    have hw := row_error_large ht hp hk hx hu hz hl he.le hg
    unfold charge
    unfold rowError allowanceAt at hw
    push_cast at hw
    linarith only [hw]
  unfold lengthFloor
  linarith only [mul_lt_mul_of_pos_left hh hn,
    congrArg (fun v : ℝ => (↑(c.p-t) : ℝ)*v) he]

end Patterns.Weighted.AxisFlow
