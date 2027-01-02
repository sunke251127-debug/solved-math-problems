import Patterns.AxisFlowTransportNineThresholds

/-!
# The variable-length branch at width nine

Use the budget with slope eight ninths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem nine_length (hk : 4 ≤ k) (hs : k ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ k)
    (hd : 1 ≤ d) (hw : 40 ≤ t ∨ 9*d+3 ≤ t) :
    DirectCost 9 s q t d (fullCost 9 k s q t (8/9)) := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  apply pure_length_cost
  push_cast
  apply le_of_mul_le_mul_right _ (show 0 < ((t:ℝ)+2)*(t+3) by positivity)
  linarith only [nine_length_bound hx hd hw,
    mul_le_mul_of_nonneg_right (nine_floor (hk.trans hs) hq (hr.trans hs) t)
      (show 0 ≤ ((t:ℝ)+1)*(d:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right (moment_slots hs hr)
      (show 0 ≤ (7*(d:ℝ)-1)^2*((t:ℝ)+2)*(t+3) by positivity)]

end Patterns.Weighted.AxisFlow
