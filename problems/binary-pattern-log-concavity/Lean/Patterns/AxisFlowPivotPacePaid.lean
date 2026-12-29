import Patterns.AxisFlowPivotPaceWeight

/-!
# Subtracting the same correction for every split

Both endpoints of a pair are measured against one common upper
factor. Its cost is independent of the order of the two rows. When
the weight vanishes the ordinary diagonal comparison suffices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_discount (hk : k ≤ s) (hl : 0 ≤ L) (hy : 0 < Y)
    (hc : (1+fiveFee L)*(Y-1)^2 ≤ X*Y)
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hw : 1 ≤ w) (hr' : r ≤ s+1) (hw' : w ≤ s+1)
    (ht : n=sliceStart 5 s r i a+t) (hv : n=sliceStart 5 s w j a+v)
    (hm : (t:ℝ)+v ≤ 2*L) :
    let S := raisedRaw 5 s n r i a
    let T := raisedRaw 5 s n w j a
    0 < S.mid*T.mid →
    S.lo*T.hi ≤ Y*(S.mid*T.mid) → S.hi*T.lo ≤ Y*(S.mid*T.mid) →
    S.excess T ≤ (X-fiveCredit k L)*(S.mid*T.mid) := by
  rcases (five_credit_nn k L).eq_or_lt with h|h
  · intro S T hmid h₁ h₂
    have hS := raised_sound (by decide : 1 ≤ 5) hs hr hr' n i a
    have hT := raised_sound (by decide : 1 ≤ 5) hs hw hw' n j a
    rw [← h,sub_zero]
    refine product_excess (D:=0) hy hmid h₁ h₂ ?_ ?_
    · rw [sub_zero,one_mul,sq]
      exact hS.product_bound hT
    have hf : 0 ≤ fiveFee L := by unfold fiveFee; positivity
    linarith only [hc,mul_nonneg hf (sq_nonneg (Y-1))]
  refine five_product_excess hs hr hw hr' hw' ht hv hm hy ?_
  linarith only [hc,five_credit_pay hk hl h Y]

theorem five_fee_scale (hl : 0 ≤ L) :
    1+fiveFee L ≤ 6/5 := by linarith only [five_fee_bound hl]

end Patterns.Weighted.AxisFlow
