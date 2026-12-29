import Patterns.AxisFlowTransportShiftBound

/-!
# Comparing a mixed product directly

Use the diagonal minors to control the smaller mixed product. Only
the larger one needs a separate estimate. This retains the two
offsets of the middle entries in the ratio.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem product_factor (ha : 0 < A) (hb : 0 < B) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hl : A*L=C*X) (hr : B*R=D*Y) (he : C*D ≤ y*(A*B)) :
    L*R ≤ y*(X*Y) := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  rw [show A*B*(L*R)=(A*L)*(B*R) by ring,hl,hr]
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hx hy)]

variable {S T : ScoreSlice}

theorem ScoreSlice.Sound.product_bound (hs : S.Sound) (ht : T.Sound) :
    (S.lo*T.hi)*(S.hi*T.lo) ≤ S.mid*T.mid*(S.mid*T.mid) := by
  have he := mul_le_mul hs.diagonal ht.diagonal (mul_nonneg ht.lower ht.upper)
    (sq_nonneg S.mid)
  linarith only [he]

theorem ScoreSlice.Sound.direct_upper (hs : S.Sound) (ht : T.Sound)
    (hv : 0 < S.mid*T.mid) (hl : S.reverse T)
    (he : S.hi*T.lo ≤ y*(S.mid*T.mid)) (hc : (y-1)^2 ≤ x*y) :
    S.excess T ≤ x*(S.mid*T.mid) := by
  unfold ScoreSlice.excess
  unfold ScoreSlice.reverse at hl
  rw [add_comm]
  refine excess_ratio (hv.trans hl) hv hv.le (le_of_eq (mul_comm _ _))
    (hs.product_bound ht) (ratio_majorant hv (le_of_lt hl) he hc)

theorem ScoreSlice.Sound.direct_lower (hs : S.Sound) (ht : T.Sound)
    (hv : 0 < S.mid*T.mid) (hl : S.forward T)
    (he : S.lo*T.hi ≤ y*(S.mid*T.mid)) (hc : (y-1)^2 ≤ x*y) :
    S.excess T ≤ x*(S.mid*T.mid) := by
  unfold ScoreSlice.excess
  unfold ScoreSlice.forward at hl
  refine excess_ratio (hv.trans hl) hv hv.le (le_of_eq (mul_comm _ _)) ?_
    (ratio_majorant hv (le_of_lt hl) he hc)
  rw [mul_comm (S.hi*T.lo)]
  exact hs.product_bound ht

end Patterns.Weighted.AxisFlow
