import Patterns.AxisFlowSixSpreadDiscount

/-!
# Recovering the signed estimate for a pair

Separate the previous-hit contribution and express the balance as a multiple of the spread.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

theorem balance_of_cost {S T : ScoreSlice} (hi : 1 ≤ i) (ht : T.Sound)
    (hh : S.excess T ≤ (((i:ℝ)-j)^2*(X+credit k L/((i:ℝ)+j))-credit k L)*
      (S.mid*T.mid))
    (he : S.allowance k i (SlotDelay.charge k j) 0 X) : Balanced k i j L S T := by
  have hp : 0 < i := by omega
  have hn : 0 < (i:ℝ)+j := by positivity
  have hs : ((k:ℝ)+1)*((i:ℝ)-j)^2*X*(S.mid*T.mid) ≤
      SlotDelay.charge k j*(((i:ℝ)-j)^2/i*(S.prev*T.mid)) := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
    unfold ScoreSlice.allowance at he
    linarith only [mul_le_mul_of_nonneg_right he
      (mul_nonneg (sq_nonneg ((i:ℝ)-j)) ht.center)]
  have hb : weight k L (i+j)*hitSpread i j =
      ((k:ℝ)+1)*(((i:ℝ)-j)^2*(credit k L/((i:ℝ)+j))-credit k L) := by
    rw [weight,Nat.cast_add,hitSpread]
    field_simp
  rw [Balanced,hb]
  linarith only [hs,mul_le_mul_of_nonneg_left hh (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem balance_of_frame (F : PairFrame 6 k s r w i j)
    (hr : 2*i ≤ r) (ht : n=sliceStart 6 s r i a+t)
    (hh : let S := raisedRaw 6 s n r i a
          let T := raisedRaw 6 s n w j a
          S.excess T ≤ (limit k s (r-2*i) (r-i) t i j L-credit k L)*(S.mid*T.mid)) :
    Balanced k i j L (raisedRaw 6 s n r i a) (raisedRaw 6 s n w j a) := by
  have hi := F.ranges.2.2.2.2
  exact balance_of_cost hi (F.raised a n).2 hh
    (exact_raised_allowance (by decide) hi hr ht (base_budget _ _ _ _ _ _))

end SixSpread

end Patterns.Weighted.AxisFlow
