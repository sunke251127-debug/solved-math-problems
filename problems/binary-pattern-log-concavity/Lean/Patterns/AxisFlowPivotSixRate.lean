import Patterns.AxisFlowPivotSixScalar

/-!
# A coefficient bound with a slot-dependent factor

Use the polynomial bound at the sum of the slot counts.
The resulting factor decreases with the number of unused
slots, so taking the largest possible number is sufficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixMoment

def multiplier (Q T : ℝ) := (19*Q+7*T+12)/(20*Q)

theorem mult_pos (hq : 0 < X) (ht : 0 ≤ Y) : 0 < multiplier X Y := by
  unfold multiplier
  positivity

set_option maxHeartbeats 950000 in
theorem full (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    let X := (s:ℝ)+q
    240*(X-1)*(X+1)^2*(2*(t:ℝ)+7)^2 ≤
      (19*X+14*t+5)*prevRate 6 s q t*((t:ℝ)+1)*(t+2)*(t+5)*(t+6) := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  dsimp only
  apply le_of_mul_le_mul_right _ (show 0 < ((t:ℝ)+3)*(t+4) by positivity)
  linarith only [scalar hx (Nat.cast_nonneg (α:=ℝ) t),mul_le_mul_of_nonneg_left
    (floor_bound hs hq hr t)
    (show 0 ≤ ((t:ℝ)+5)*(t+6)*(19*((s:ℝ)+q)+14*t+5) by positivity)]

set_option maxHeartbeats 1100000 in
theorem slots (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    240*((s:ℝ)+q+1)^2*(2*(t:ℝ)+7)^2*q ≤
      (19*(q:ℝ)+7*t+12)*prevRate 6 s q t*((t:ℝ)+1)*(t+2)*(t+5)*(t+6) := by
  have hx : (q:ℝ)+1 ≤ s := by exact_mod_cast hr
  have he : (q:ℝ)*(19*((s:ℝ)+q)+14*t+5) ≤ (19*(q:ℝ)+7*t+12)*(s+q-1) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 7*(t:ℝ)+12 by positivity)]
  have h := prev_rate_pos (by decide : 1 ≤ 6) s q t
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)+q-1 by
    linarith only [hx,show 1 ≤ (q:ℝ) by exact_mod_cast hq])
  linarith only [mul_le_mul_of_nonneg_left (full hs hq hr t) (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_right he
      (show 0 ≤ prevRate 6 s q t*((t:ℝ)+1)*(t+2)*(t+5)*(t+6) by positivity)]

theorem rate (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    scaledMove 6 s q t (1/3*multiplier q t) := by
  have hn : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  unfold scaledMove multiplier
  push_cast
  field_simp
  linarith only [slots hs hq hr t,mul_nonneg (sq_nonneg ((s:ℝ)-(q+1)))
    (show 0 ≤ (2*(t:ℝ)+7)^2*q by positivity)]

end SixMoment

end Patterns.Weighted.AxisFlow
