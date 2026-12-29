import Patterns.AxisFlowTransportNineLine

/-!
# The short-product bound in terms of the slot count

Absorb the product of the two slot counts into the polynomial.
The previous-entry ratio pays for the left-hand factors.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 800000 in
theorem nine_short_slots (hk : 4 ≤ k) (hs : k ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ k)
    (ht : t ≤ 39) :
    580*((k:ℝ)+1)*(q+1)*((s:ℝ)+q-1)*(s+q) ≤
      ((t:ℝ)+1)*(t+2)*prevRate 9 s q t*nineLine ((s:ℝ)+q) t*(nineLine ((s:ℝ)+q) t+1) := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have hy : (t:ℝ) ≤ 39 := by exact_mod_cast ht
  have hl := nine_line_pos hx hy
  have hm : 0 < (s:ℝ)+q-1 := by linarith only [hx]
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)+3 by positivity)
  linarith only [nine_short hx (Nat.cast_nonneg (α:=ℝ) t) hy,
    mul_le_mul_of_nonneg_right (moment_slots hs hr)
      (show 0 ≤ ((s:ℝ)+q-1)*(s+q)*(t+3) by positivity),
    mul_le_mul_of_nonneg_right (nine_floor (hk.trans hs) hq (hr.trans hs) t)
      (show 0 ≤ nineLine ((s:ℝ)+q) t*(nineLine ((s:ℝ)+q) t+1) by positivity)]

end Patterns.Weighted.AxisFlow
