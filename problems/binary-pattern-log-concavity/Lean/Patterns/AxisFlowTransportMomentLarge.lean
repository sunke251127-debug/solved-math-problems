import Patterns.AxisFlowTransportMomentSlots

/-!
# Forward payment from length fourteen

Use the translated polynomial without dropping the smaller
slot factor. The slope is fifteen sixteenths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem moment_large (hp : 11 ≤ p) (hk : 4 ≤ k) (hs : k ≤ s)
    (hq : 1 ≤ q) (hr : q+1 ≤ k) (ht : 14 ≤ t) :
    16*((p:ℝ)-2)^2*((k:ℝ)+1)*(q+1) ≤ ((t:ℝ)+1)^2*(15/16*prevRate p s q t) := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have he := moment_long hx (by exact_mod_cast ht : (14:ℝ) ≤ t)
  have hf := moment_floor hp (hk.trans hs) hq (hr.trans hs) t
  have hu := moment_slots hs hr
  apply le_of_mul_le_mul_right _ (show 0 < ((t:ℝ)+2)*(t+3) by positivity)
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ((p:ℝ)-2)),
    mul_le_mul_of_nonneg_left hf (show 0 ≤ (t:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ ((p:ℝ)-2)^2*((t:ℝ)+2)*(t+3) by positivity)]

theorem moment_short_floor (hp : 11 ≤ p) (hs : 4 ≤ s)
    (hq : 1 ≤ q) (hr : q+1 ≤ s) (ht : t ≤ 13) :
    125/16*(((s:ℝ)+q+1)*(s+q)*((s:ℝ)+q-1))*((p:ℝ)-2)^2 ≤
      15/16*((s:ℝ)+q+5)*((t:ℝ)+1)*(t+2)*prevRate p s q t := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have he := moment_short hx (Nat.cast_nonneg (α:=ℝ) t) (by exact_mod_cast ht)
  have hf := moment_floor hp hs hq hr t
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)+3 by positivity)
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ((p:ℝ)-2)),
    mul_le_mul_of_nonneg_left hf (show 0 ≤ (s:ℝ)+q+5 by positivity)]

end Patterns.Weighted.AxisFlow
