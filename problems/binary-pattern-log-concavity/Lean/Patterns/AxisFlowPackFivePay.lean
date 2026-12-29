import Patterns.AxisFlowPackFiveFactor

/-!
# The signed comparison pays for one pair of hits

This is the return from the polynomial to the unscaled inequality.
The monotonicity lemma transfers the comparison to the actual
forward bound, even in a cone where the original estimate suffices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace FiveCheck
open Packed

variable {k s q j d t e : ℕ} {L : ℝ}

theorem pay (bonus : Bool) (hk : 4 ≤ k) (hs : k ≤ s) (hu : s ≤ k+1)
    (hq : 1 ≤ q) (hr : q+2*(j+d) ≤ k+1) (hd : 1 ≤ d)
    (hl : 2*(t:ℝ)+3*d ≤ 2*L) (hv : 2*L ≤ 2*(t:ℝ)+3*d+2)
    (he : (s:ℝ)=q+2*((j:ℝ)+d)-1+e)
    (hb : bonus=true → 2*(t+3*(d-1)) ≤ s)
    (h : 0 ≤ form bonus (q:ℝ) j d t e)
    (hy : 1 ≤ fiveScaled s q t d) :
    (1+fiveFee L)*(fiveScaled s q t d-1)^2 ≤
      fiveLimit k s q (q+(j+d)) t (j+d) j L*fiveScaled s q t d := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hj : (j:ℝ) < s+2 := by exact_mod_cast (by omega : j < s+2)
  have h₁ := Nat.cast_nonneg (α:=ℝ) j
  have h₂ := Nat.cast_nonneg (α:=ℝ) t
  have hp : 0 ≤ L := by linarith only [hl,hd',h₂]
  have hf := scaled_le bonus (hk.trans hs) hq hd hb
  apply FiveMoment.ratio_transfer hy hf (by unfold fiveFee; positivity)
  have hx := from_sign bonus hs' hq' h₁ hd' h₂ hj he h
  have hc := cost_lower hk hs hq (by omega) (by omega : j ≤ k+1) d t
  have ha := credit_lower hs' hu (zero_lt_one.trans_le hd') h₂ h₁ hp hv
  rw [fiveLimit,Nat.cast_add,add_sub_cancel_left]
  exact (mul_le_mul_of_nonneg_right (fee_upper (zero_le_one.trans hd') h₂ hl)
    (sq_nonneg _)).trans (hx.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hc ha) (sq_nonneg _))
      (zero_le_one.trans (hy.trans hf))))

end FiveCheck
end Patterns.Weighted.AxisFlow
