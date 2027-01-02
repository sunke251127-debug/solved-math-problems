import Patterns.AxisFlowOctRate

/-!
# Uniform cost of an interior move for the two widths

The discount from the placement count will absorb the
extra multiplier in the scaled cost test.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace EightNine

set_option maxHeartbeats 1500000 in
theorem at_eight (hp : 8 ≤ p) (hu : p ≤ 9) (hs : 4 ≤ s)
    (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    (s:ℝ)*(q+1)*((p:ℝ)-2)^2*(2*(t:ℝ)+9)^2 ≤
      4/27*multiplier q t*prevRate p s q t*((t:ℝ)+1)*(t+2)*(t+7)*(t+8) := by
  have hn : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  unfold multiplier
  field_simp
  linarith only [slots hp hu hs hq hr t,mul_nonneg (sq_nonneg ((s:ℝ)-(q+1)))
    (show 0 ≤ ((p:ℝ)-2)^2*(2*(t:ℝ)+9)^2*q by positivity)]

set_option maxHeartbeats 1100000 in
theorem rate (hp : 8 ≤ p) (hu : p ≤ 9) (hs : 4 ≤ s)
    (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    scaledMove p s q t (4/27*multiplier q t) := by
  have hd : 6 ≤ (p:ℝ)-2 := by linarith only [show (8:ℝ) ≤ p by exact_mod_cast hp]
  have he := move_dilute (Nat.cast_nonneg (α:=ℝ) t) (by norm_num : (0:ℝ) ≤ 6) hd
  have hh : 0 ≤ ((t:ℝ)+p-1)*((t:ℝ)+p) := by
    have hn : 0 ≤ (t:ℝ)+p-1 := by linarith only [hd,Nat.cast_nonneg (α:=ℝ) t]
    positivity
  unfold scaledMove
  apply le_of_mul_le_mul_right _ (show 0 < ((t:ℝ)+7)*(t+8) by positivity)
  linarith only [mul_le_mul_of_nonneg_right (at_eight hp hu hs hq hr t) hh,
    mul_le_mul_of_nonneg_left he (show 0 ≤ (s:ℝ)*(q+1)*((p:ℝ)-2)^2 by positivity)]

theorem cost (hp : 8 ≤ p) (hu : p ≤ 9) (hk : k ≤ s) (hs : 4 ≤ s)
    (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    moveCost t ((p:ℝ)-2)/multiplier q t ≤ fullCost p k s q t (scoreLift s*(4/27)) := by
  have he := scaled_move_cost (by omega : 2 ≤ p) (by omega) hk (rate hp hu hs hq hr t)
  have hp := mult_pos (by exact_mod_cast (show 0 < q by omega) : 0 < (q:ℝ))
    (Nat.cast_nonneg (α:=ℝ) t)
  rw [div_le_iff₀ hp]
  apply he.trans
  rw [fullCost,fullCost]
  exact le_of_eq (by ring)

end EightNine

end Patterns.Weighted.AxisFlow
