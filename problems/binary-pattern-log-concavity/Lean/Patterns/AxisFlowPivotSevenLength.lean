import Patterns.AxisFlowPivotSevenSquare
import Patterns.AxisFlowTransportMoveTest

/-!
# The preceding coefficient pays for the full length cost

Normalize by the squared shift and use the monotonicity of
the remaining length factor in the width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SevenMoment

set_option maxHeartbeats 900000 in
theorem length (hp : 7 ≤ p) (hs : 4 ≤ s)
    (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    (s:ℝ)*(q+1)*((p:ℝ)-2)^2*(2*(t:ℝ)+8)^2 ≤
      1/3*prevRate p s q t*((t:ℝ)+1)*(t+2)*(t+6)*(t+7) := by
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)+3 by positivity)
  linarith only [mul_le_mul_of_nonneg_left (slots hs hq (Nat.cast_nonneg (α:=ℝ) t))
      (sq_nonneg ((p:ℝ)-2)),
    mul_le_mul_of_nonneg_right (floor_bound hp hs hq hr t)
      (show 0 ≤ ((t:ℝ)+6)*(t+7) by positivity)]

set_option maxHeartbeats 900000 in
theorem rate (hp : 7 ≤ p) (hs : 4 ≤ s)
    (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    (s:ℝ)*(q+1)*((p:ℝ)-2)^2*(2*(t:ℝ)+p+1)^2 ≤
      1/3*prevRate p s q t*((t:ℝ)+1)*(t+2)*(t+p-1)*(t+p) := by
  have hd : 5 ≤ (p:ℝ)-2 := by linarith only [show (7:ℝ) ≤ p by exact_mod_cast hp]
  have he := move_dilute (Nat.cast_nonneg (α:=ℝ) t) (by norm_num : (0:ℝ) ≤ 5) hd
  have hh : 0 ≤ ((t:ℝ)+p-1)*((t:ℝ)+p) := by
    have hn : 0 ≤ (t:ℝ)+p-1 := by linarith only [hd,Nat.cast_nonneg (α:=ℝ) t]
    positivity
  apply le_of_mul_le_mul_right _ (show 0 < ((t:ℝ)+6)*(t+7) by positivity)
  linarith only [mul_le_mul_of_nonneg_right (length hp hs hq hr t) hh,
    mul_le_mul_of_nonneg_left he (show 0 ≤ (s:ℝ)*(q+1)*((p:ℝ)-2)^2 by positivity)]

end SevenMoment

end Patterns.Weighted.AxisFlow
