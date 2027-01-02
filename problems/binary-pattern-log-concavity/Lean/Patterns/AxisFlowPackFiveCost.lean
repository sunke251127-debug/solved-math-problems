import Patterns.AxisFlowPackFiveReady

/-!
# A uniform lower bound for the previous-hit contribution

The free order s can exceed the score k by one. Increasing the
score in the slot factor and omitting the resulting extra factor
of at least one gives a lower bound with s alone.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace FiveCheck
open Packed

variable {k s q j : ℕ}

theorem slot_lower (hs : k ≤ s) (hp : 0 < s) (hj : j ≤ k+1) :
    ((s:ℝ)+2)/(3*s*(s+2-j)) ≤ scoreLift s*slotSlope k j/(k+1) := by
  have hs' : (k:ℝ) ≤ s := by exact_mod_cast hs
  have hp' : 0 < (s:ℝ) := by exact_mod_cast hp
  have hj' : (j:ℝ) ≤ k+1 := by exact_mod_cast hj
  have h₁ : 0 < (k:ℝ)+2-j := by linarith only [hj']
  have h₂ : 0 < (s:ℝ)+2-j := by linarith only [hs',hj']
  have he : ((s:ℝ)+2)/(3*(s+2-j)) ≤ slotSlope k j := by
    rw [slotSlope,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α:=ℝ) j)]
  have hx : 0 ≤ slotSlope k j := by unfold slotSlope; positivity
  rw [show ((s:ℝ)+2)/(3*s*(s+2-j)) = ((s:ℝ)+2)/(3*(s+2-j))/s by field_simp]
  apply le_trans (div_le_div_of_nonneg_right he hp'.le)
  unfold scoreLift
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hs' hx]

theorem cost_lower (hk : 4 ≤ k) (hs : k ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s)
    (hj : j ≤ k+1) (d t : ℕ) :
    cost s q j d t ≤ fiveBase k s q (q+(j+d)) t j := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hu : (j:ℝ) ≤ s+1 := by exact_mod_cast (by omega : j ≤ s+1)
  have hv : 0 < (s:ℝ)+2-j := by linarith only [hu]
  have hx : 0 ≤ ((s:ℝ)+2)/(3*s*(s+2-j)) := by positivity
  have he := FiveMoment.floor_bound (hk.trans hs) hq hr t
  have hw := (prev_rate_pos (by decide : 1 ≤ 5) s q t).le
  have h₁ := mul_le_mul_of_nonneg_left he hx
  have h₂ := mul_le_mul_of_nonneg_right (slot_lower hs (by omega) hj)
    (mul_nonneg (show 0 ≤ ((t:ℝ)+1)*(t+2)*(t+3) by positivity) hw)
  have h₃ := h₁.trans h₂
  rw [cost,cubic_eq,fiveBase]
  push_cast
  rw [← add_assoc (q:ℝ) (j:ℝ) (d:ℝ)]
  field_simp at h₃ ⊢
  linarith only [h₃]

end FiveCheck
end Patterns.Weighted.AxisFlow
