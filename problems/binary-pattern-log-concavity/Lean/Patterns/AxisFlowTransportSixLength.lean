import Patterns.AxisFlowTransportSixSquare

/-!
# The scalar bound at the smallest displacement

Absorb the two slot counts into the polynomial bound and
cancel the extra length factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 900000 in
theorem six_length (hp : 6 ≤ p) (hu : p ≤ 8) (hk : 4 ≤ k) (hs : k ≤ s)
    (hq : 1 ≤ q) (hr : q+1 ≤ k) (t : ℕ) :
    ((k:ℝ)+1)*(q+1)*((p:ℝ)-2)^2*(2*(t:ℝ)+7)^2 ≤
      4/5*prevRate p s q t*((t:ℝ)+1)*(t+2)*(t+5)*(t+6) := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)+3 by positivity)
  linarith only [mul_le_mul_of_nonneg_left (six_square hx (Nat.cast_nonneg (α:=ℝ) t))
      (sq_nonneg ((p:ℝ)-2)),
    mul_le_mul_of_nonneg_right (six_floor hp hu (hk.trans hs) hq (hr.trans hs) t)
      (show 0 ≤ ((t:ℝ)+5)*(t+6) by positivity),
    mul_le_mul_of_nonneg_right (moment_slots hs hr)
      (show 0 ≤ ((p:ℝ)-2)^2*(2*(t:ℝ)+7)^2*(t+3) by positivity)]

end Patterns.Weighted.AxisFlow
