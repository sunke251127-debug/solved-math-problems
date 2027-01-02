import Patterns.AxisFlowStemValid

/-!
# From the cleared polynomial to the reference gap

Clearing the positive reference denominator turns the
coefficient calculation into a bound on the allowable
horizontal error. The diagonal inequality then yields a
strict comparison with the reference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {z x y k s t A B M L D H U X Y : ℝ}

namespace Stem

def reserve (k s t z : ℝ) :=
  (k+1-Third.target z)*(s+1)*(t+1)-(k+1)*s*t

theorem reserve_bound (hz : 0 ≤ z) (h : 0 ≤ test k s t z 1 L D) :
    (k+1)*s*t*z*(s+t+1)*D^2 < reserve k s t z*(t+1)*L^2 := by
  have he : test k s t z 1 L D+1 = 5*(1+2*z)^2*
      (reserve k s t z*(t+1)*L^2-(k+1)*s*t*z*(s+t+1)*D^2) := by
    unfold test reserve Third.target
    field_simp
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show 0 ≤ 5*(1+2*z)^2 by positivity)
  rw [← he]
  linarith only [h]

theorem reserve_gain (hb : 0 < B) (hk : 0 ≤ k) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hd : (s+1)*(t+1)*A ≤ s*t*M)
    (he : (k+1)*s*t*(M-B^2) < reserve k s t z*B^2) :
    Third.target z < (k+1)*(1-A/B^2) := by
  rw [show 1-A/B^2=(B^2-A)/B^2 by rw [sub_div,div_self (sq_pos_of_pos hb).ne'],
    ← mul_div_assoc,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (s+1)*(t+1) by positivity)
  unfold reserve at he
  linarith only [he,mul_le_mul_of_nonneg_left hd (show 0 ≤ k+1 by positivity)]

end Stem

end Patterns.Weighted.AxisFlow
