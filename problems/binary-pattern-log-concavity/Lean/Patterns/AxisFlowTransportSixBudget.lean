import Patterns.AxisFlowTransportSixLength

/-!
# Paying the interior forward cost at three widths

A longer displacement decreases the cost per squared step.
The same slope of four fifths covers six, seven and eight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 900000 in
theorem six_test (hp : 6 ≤ p) (hu : p ≤ 8) (hk : 4 ≤ k) (hs : k ≤ s)
    (hq : 1 ≤ q) (hr : q+1 ≤ k) (t : ℕ) :
    moveTest p k q t (4/5) (prevRate p s q t) := by
  have hd : 4 ≤ (p:ℝ)-2 := by linarith only [show (6:ℝ) ≤ p by exact_mod_cast hp]
  have he := move_dilute (Nat.cast_nonneg (α:=ℝ) t) (by norm_num : (0:ℝ) ≤ 4) hd
  have hh : 0 ≤ ((t:ℝ)+p-1)*((t:ℝ)+p) := by
    have hn : 0 ≤ (t:ℝ)+p-1 := by linarith only [hd,Nat.cast_nonneg (α:=ℝ) t]
    positivity
  unfold moveTest
  apply le_of_mul_le_mul_right _ (show 0 < ((t:ℝ)+5)*(t+6) by positivity)
  linarith only [mul_le_mul_of_nonneg_right (six_length hp hu hk hs hq hr t) hh,
    mul_le_mul_of_nonneg_left he (show 0 ≤ ((k:ℝ)+1)*(q+1)*((p:ℝ)-2)^2 by positivity)]

theorem six_budget (hp : 6 ≤ p) (hu : p ≤ 8) (hk : 4 ≤ k) (hs : k ≤ s) :
    MoveBudget p k s (4/5) := by
  intro q t hq hr
  exact move_test (by omega) (six_test hp hu hk hs hq hr t)

end Patterns.Weighted.AxisFlow
