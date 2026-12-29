import Patterns.AxisFlowTransportRatio

/-!
# Comparing the scalar cost by a one-sided ratio bound

A strict excess determines which quotient is larger. Monotonicity
of the cost on this side of one is the product of two nonnegative
linear differences.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ratio_majorant (hv : 0 < V) (hv' : V ≤ U) (hu : U ≤ y*V)
    (hy : (y-1)^2 ≤ x*y) : (U-V)^2 ≤ x*(U*V) := by
  have hh : 1 ≤ y := by
    apply le_of_mul_le_mul_right _ hv
    rw [one_mul]
    exact hv'.trans hu
  have hz : 0 < y := zero_lt_one.trans_le hh
  have hs : 0 ≤ y*U-V := by linarith only [hu,mul_le_mul_of_nonneg_left hv' hz.le,hv']
  apply le_of_mul_le_mul_left _ hz
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hs,
    mul_le_mul_of_nonneg_right hy (mul_pos (hv.trans_le hv') hv).le]

variable {S T : ScoreSlice}

theorem ScoreSlice.Sound.forward_order (hs : S.Sound) (ht : T.Sound)
    (hl : S.forward T) (hp : 0 < T.lo*S.mid) :
    T.lo*S.mid < S.lo*T.mid := by
  unfold ScoreSlice.forward at hl
  apply lt_of_mul_lt_mul_left _ (mul_nonneg hs.center ht.center)
  linarith only [mul_lt_mul_of_pos_right hl hp,
    mul_le_mul_of_nonneg_left ht.diagonal (mul_nonneg hs.lower hs.center)]

theorem ScoreSlice.Sound.reverse_order (hs : S.Sound) (ht : T.Sound)
    (hl : S.reverse T) (hp : 0 < T.hi*S.mid) :
    T.hi*S.mid < S.hi*T.mid := by
  unfold ScoreSlice.reverse at hl
  apply lt_of_mul_lt_mul_left _ (mul_nonneg hs.center ht.center)
  linarith only [mul_lt_mul_of_pos_right hl hp,
    mul_le_mul_of_nonneg_left ht.diagonal (mul_nonneg hs.upper hs.center)]

end Patterns.Weighted.AxisFlow
