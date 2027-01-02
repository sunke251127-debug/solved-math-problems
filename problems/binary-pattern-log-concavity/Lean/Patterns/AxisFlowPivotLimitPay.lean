import Patterns.AxisFlowPivotLimit

/-!
# Returning from the normalized cost to a pair of coefficients

The previous-hit term pays for the first part of the allowance.
The remaining signed term is exactly the contribution from the
variance comparison at this hit total.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ScoreSlice.balance_of_cost {S T : ScoreSlice} (hi : 1 ≤ i) (ht : T.Sound)
    (hh : S.excess T ≤ (((i:ℝ)-j)^2*(X+fiveCredit k L/((i:ℝ)+j))-fiveCredit k L)*
      (S.mid*T.mid))
    (he : S.allowance k i (slotSlope k j) 0 X) : S.Balanced k i j L T := by
  have hp : 0 < i := by omega
  have hn : 0 < (i:ℝ)+j := by positivity
  have hs : ((k:ℝ)+1)*((i:ℝ)-j)^2*X*(S.mid*T.mid) ≤
      slotSlope k j*(((i:ℝ)-j)^2/i*(S.prev*T.mid)) := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
    unfold allowance at he
    linarith only [mul_le_mul_of_nonneg_right he
      (mul_nonneg (sq_nonneg ((i:ℝ)-j)) ht.center)]
  have hb : fiveWeight k L (i+j)*hitSpread i j =
      ((k:ℝ)+1)*(((i:ℝ)-j)^2*(fiveCredit k L/((i:ℝ)+j))-fiveCredit k L) := by
    rw [fiveWeight,Nat.cast_add,hitSpread]
    field_simp
  rw [Balanced,hb]
  linarith only [hs,mul_le_mul_of_nonneg_left hh (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem PairFrame.balance_of_cost (F : PairFrame 5 k s r w i j)
    (hr : 2*i ≤ r) (ht : n=sliceStart 5 s r i a+t)
    (hh : let S := raisedRaw 5 s n r i a
          let T := raisedRaw 5 s n w j a
          S.excess T ≤ (fiveLimit k s (r-2*i) (r-i) t i j L-fiveCredit k L)*(S.mid*T.mid)) :
    (raisedRaw 5 s n r i a).Balanced k i j L (raisedRaw 5 s n w j a) := by
  have hi := F.ranges.2.2.2.2
  exact ScoreSlice.balance_of_cost hi (F.raised a n).2 hh
    (exact_raised_allowance (by decide) hi hr ht (five_base_budget _ _ _ _ _ _))

end Patterns.Weighted.AxisFlow
