import Patterns.AxisFlowDelayPrevious

/-!
# The slope allowed by the slot count

Truncating the smaller hit index makes the formula
positive away from the support as well.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

def charge (k j : ℕ) := 4/9*slotSlope k (min j (k+1))

theorem charge_lower (k j : ℕ) : 4/27 ≤ charge k j := by
  unfold charge
  linarith only [slot_slope_lower (min_le_right j (k+1))]

theorem charge_pos (k j : ℕ) : 0 < charge k j :=
  lt_of_lt_of_le (by norm_num) (charge_lower _ _)

theorem charge_eq (hj : j ≤ k+1) :
    charge k j*((k:ℝ)+2-j) = 4/27*((k:ℝ)+2) := by
  have hh : (j:ℝ) ≤ k+1 := by exact_mod_cast hj
  have h : 0 < (k:ℝ)+2-j := by linarith
  rw [charge,min_eq_left hj,slotSlope]
  field_simp
  <;> ring

theorem factor_lower (hp : 7 ≤ p) (hs : 4 ≤ s) (hj : j ≤ k+1) (q t : ℕ) :
    13/2*((k:ℝ)+2) ≤ charge k j*((k:ℝ)+2-j)*prevRate p s q t := by
  rw [charge_eq hj]
  have hx : 7 ≤ (p:ℝ) := by exact_mod_cast hp
  have hh : 13/2 ≤ 4/27*prevRate p s q t := by
    linarith only [previous hp hs q t,pow_le_pow_left₀ (by norm_num) hx 2]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (k:ℝ)+2 by positivity)]

end SlotDelay

end Patterns.Weighted.AxisFlow
