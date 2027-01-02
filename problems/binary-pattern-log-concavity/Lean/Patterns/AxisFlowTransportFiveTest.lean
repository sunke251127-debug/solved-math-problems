import Patterns.AxisFlowTransportFiveCover

/-!
# The width-five cost inequality

With the slot factor W and preceding ratio H separated, the
same test can be used for each of the three length ranges.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def FiveCost (W H Y : ℝ) : Prop :=
  45*W*(Y+3)^2 ≤ H*(Y+1)*(Y+2)*(Y+4)*(Y+5)

theorem five_cost_test (he : FiveCost (((k:ℝ)+1)*(q+1)) A t) :
    moveTest 5 k q t (4/5) A := by
  unfold FiveCost at he
  unfold moveTest
  push_cast
  linarith only [he]

set_option maxHeartbeats 900000 in
theorem five_middle_cost (hx : 5 ≤ X) (hy : 0 ≤ Y) (hm : FiveMiddle X Y)
    (hs : 4*A ≤ (X+1)*(X+3))
    (he : fivePoly X Y ≤ X*(Y+1)*(Y+2)*(Y+3)*B) : FiveCost A B Y := by
  have hx' : 0 < X := by linarith
  unfold FiveMiddle at hm
  unfold FiveCost
  apply le_of_mul_le_mul_right _ (show 0 < X*(Y+3) by positivity)
  linarith only [hm,mul_le_mul_of_nonneg_right he (show 0 ≤ (Y+4)*(Y+5) by positivity),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ X*(Y+3)^3 by positivity)]

theorem five_short_cost (hk : 4 ≤ k) (hs : k ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ k)
    (ht : 1 ≤ t) (hl : t+3 ≤ s+q) :
    FiveCost (((k:ℝ)+1)*(q+1)) (prevRate 5 s q t) t := by
  have hx : 5 ≤ s+q := by omega
  exact five_middle_cost (by exact_mod_cast hx : 5 ≤ (s:ℝ)+q) (Nat.cast_nonneg t)
    (five_cover hx ht hl) (moment_slots hs hr) (five_floor (hk.trans hs) hq (hr.trans hs) t)

end Patterns.Weighted.AxisFlow
