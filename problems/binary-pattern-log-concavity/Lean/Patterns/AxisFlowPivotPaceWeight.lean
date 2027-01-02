import Patterns.AxisFlowPivotPaceExcess

/-!
# A nonnegative weight for the variance estimate

Subtract the part of the diagonal estimate used in the mean-length
correction. A quadratic inequality bounds the remaining cross term.
The positive part is used only when the correction saves something.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def fiveCredit (k : ℕ) (L : ℝ) := max 0 (7/(L+16)-2/((k:ℝ)+1))

def fiveFee (L : ℝ) := 49/(4*(L+72))

theorem five_credit_nn (k : ℕ) (L : ℝ) : 0 ≤ fiveCredit k L := le_max_left _ _

theorem five_fee_bound (hl : 0 ≤ L) : fiveFee L ≤ 1/5 := by
  rw [fiveFee,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hl]

theorem five_credit_square (hk : k ≤ s) (hl : 0 ≤ L) (hc : 0 < fiveCredit k L) :
    fiveCredit k L^2 ≤ 4*fiveFee L*(8/(L+8)-3/(2*((s:ℝ)+1))-fiveCredit k L) := by
  have he : fiveCredit k L=7/(L+16)-2/((k:ℝ)+1) := by
    rw [fiveCredit] at hc ⊢
    exact max_eq_right (le_of_not_gt fun h => hc.ne' (max_eq_left h.le))
  have hh : 3/(2*((s:ℝ)+1)) ≤ 2/((k:ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show (k:ℝ) ≤ s by exact_mod_cast hk,Nat.cast_nonneg (α:=ℝ) s]
  have hu : fiveCredit k L ≤ 7/(L+16) := he.le.trans (sub_le_self _ (by positivity))
  apply (pow_le_pow_left₀ hc.le hu 2).trans
  have hf : 0 ≤ 4*fiveFee L := by unfold fiveFee; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show 8/(L+8)-7/(L+16) ≤ 8/(L+8)-3/(2*((s:ℝ)+1))-fiveCredit k L by
      linarith only [he,hh]) hf)
  unfold fiveFee
  field_simp
  linarith only [hl]

theorem five_credit_pay (hk : k ≤ s) (hl : 0 ≤ L) (hc : 0 < fiveCredit k L) (Y : ℝ) :
    (Y-1)^2-(8/(L+8)-3/(2*((s:ℝ)+1))) ≤
      (1+fiveFee L)*(Y-1)^2-fiveCredit k L*Y := by
  have hf : 0 < fiveFee L := by unfold fiveFee; positivity
  apply le_of_mul_le_mul_left _ (show 0 < 4*fiveFee L by positivity)
  linarith only [five_credit_square hk hl hc,sq_nonneg (2*fiveFee L*(Y-1)-fiveCredit k L)]

end Patterns.Weighted.AxisFlow
