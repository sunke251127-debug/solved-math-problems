import Patterns.AxisFlowSixSpreadLimit

/-!
# The coefficient paid for by the previous hit

Combine the four-step estimate with the slot factor from the height of the column.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

theorem base_lower (early : Bool) (hs : 1 ≤ s) (hk : k ≤ s) (hj : j ≤ k+1)
    (hq : 1 ≤ q) (hu : q+1 ≤ s) (ht : early → t+4 ≤ s+q) (d : ℕ) :
    SixCheck.base early s q j d t ≤ base k s q (q+(j+d)) t j := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hj' : (j:ℝ) < s+2 := by exact_mod_cast (by omega : j < s+2)
  have h : 0 < (s:ℝ)+2-j := sub_pos.mpr hj'
  have he := FiveCheck.slot_lower hk (by omega : 0 < s) hj
  have hg := SixWindow.rate early hq hu ht
  have hx : 0 < SixCheck.bottom early t := by
    cases early <;> norm_num [SixCheck.bottom,SixCheck.scale] <;> positivity
  have hp := prev_rate_pos (by decide : 1 ≤ 6) s q t
  have h₁ := mul_le_mul_of_nonneg_left hg (show 0 ≤ ((s:ℝ)+2)/(3*s*(s+2-j)) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right he (mul_nonneg hp.le
    (show 0 ≤ SixCheck.bottom early t*(((t:ℝ)+1)*(t+2)) by positivity))
  have h₃ := h₁.trans h₂
  rw [SixCheck.base,base,SlotDelay.charge,min_eq_left hj]
  push_cast
  rw [← add_assoc (q:ℝ) (j:ℝ) (d:ℝ)]
  field_simp at h₃ ⊢
  linarith only [h₃]

end SixSpread

end Patterns.Weighted.AxisFlow
