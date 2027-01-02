import Patterns.AxisFlowPivotPaceProduct

/-!
# Combining the two directional upper bounds

For nonnegative factors bounded by the same positive number, their
sum is controlled by their product. This form also covers two equal
hit indices and a zero outer coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem product_excess (hy : 0 < Y) (hv : 0 < V)
    (hl : A ≤ Y*V) (hr : B ≤ Y*V) (he : A*B ≤ (1-D)*V^2)
    (hc : (Y-1)^2-D ≤ X*Y) : A+B-2*V ≤ X*V := by
  apply le_of_mul_le_mul_right _ (mul_pos hy hv)
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr),he,
    mul_le_mul_of_nonneg_right hc (sq_nonneg V)]

theorem five_product_excess (hs : 1 ≤ s) (hr : 1 ≤ r) (hw : 1 ≤ w)
    (hr' : r ≤ s+1) (hw' : w ≤ s+1)
    (ht : n=sliceStart 5 s r i a+t) (hv : n=sliceStart 5 s w j a+v)
    (hm : (t:ℝ)+v ≤ 2*L) (hy : 0 < Y)
    (hc : (Y-1)^2-(8/(L+8)-3/(2*((s:ℝ)+1))) ≤ X*Y) :
    let S := raisedRaw 5 s n r i a
    let T := raisedRaw 5 s n w j a
    0 < S.mid*T.mid →
    S.lo*T.hi ≤ Y*(S.mid*T.mid) → S.hi*T.lo ≤ Y*(S.mid*T.mid) →
    S.excess T ≤ X*(S.mid*T.mid) := by
  intro S T hmid h₁ h₂
  have hT := raised_sound (by decide : 1 ≤ 5) hs hw hw' n j a
  have hx : S.lo*S.hi*(T.lo*T.hi) ≤
      fiveDrop s t*S.mid^2*(fiveDrop s v*T.mid^2) :=
    mul_le_mul (five_diagonal hs hr hr' ht) (five_diagonal hs hw hw' hv)
      (mul_nonneg hT.lower hT.upper) (mul_nonneg (five_drop_nn _ _) (sq_nonneg _))
  refine product_excess hy hmid h₁ h₂ ?_ hc
  linarith only [hx,mul_le_mul_of_nonneg_right (five_drop_product hm s)
    (sq_nonneg (S.mid*T.mid))]

end Patterns.Weighted.AxisFlow
