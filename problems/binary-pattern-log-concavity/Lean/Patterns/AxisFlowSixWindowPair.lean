import Patterns.AxisFlowSixWindowDiagonal

/-!
# Product decay at the mean position

Both diagonal estimates hold before multiplying. Averaging the positions gives a single deduction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixWindow

theorem pair_excess (h₀ : 5 ≤ p) (hs : 1 ≤ s) (hr : 1 ≤ r) (hw : 1 ≤ w)
    (hr' : r ≤ s+1) (hw' : w ≤ s+1)
    (ht : n=sliceStart p s r i a+t) (hv : n=sliceStart p s w j a+v)
    (hm : (t:ℝ)+v ≤ 2*L) (hy : 0 < Y)
    (hc : (Y-1)^2-(8/(L+8)-3/(2*((s:ℝ)+1))) ≤ X*Y) :
    let S := raisedRaw p s n r i a
    let T := raisedRaw p s n w j a
    0 < S.mid*T.mid →
    S.lo*T.hi ≤ Y*(S.mid*T.mid) → S.hi*T.lo ≤ Y*(S.mid*T.mid) →
    S.excess T ≤ X*(S.mid*T.mid) := by
  intro S T hmid h₁ h₂
  have hT := raised_sound (by omega : 1 ≤ p) hs hw hw' n j a
  have hx : S.lo*S.hi*(T.lo*T.hi) ≤
      fiveDrop s t*S.mid^2*(fiveDrop s v*T.mid^2) :=
    mul_le_mul (diagonal h₀ hs hr hr' ht) (diagonal h₀ hs hw hw' hv)
      (mul_nonneg hT.lower hT.upper) (mul_nonneg (five_drop_nn _ _) (sq_nonneg _))
  refine product_excess hy hmid h₁ h₂ ?_ hc
  linarith only [hx,mul_le_mul_of_nonneg_right (five_drop_product hm s)
    (sq_nonneg (S.mid*T.mid))]

end SixWindow

end Patterns.Weighted.AxisFlow
