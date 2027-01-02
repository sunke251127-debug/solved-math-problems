import Patterns.AxisFlowPivotForward

/-!
# Reverse pairs with a positive intercept

The upper ratio uses exactly the original counts. The stronger
diagonal comparison takes care of the multiplier on the other side.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.raised_reverse_excess (F : PairFrame p k s r w i j)
    (hr : 2*i ≤ r)
    (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+(t+2)) :
    let S := raisedRaw p s n r i a
    let T := raisedRaw p s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*reverseCost k (r-2*i))*(S.mid*T.mid) := by
  have hd := (F.distance a).1
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show sliceStart p s w j a+2 ≤ n by omega)
  obtain ⟨hs,hu⟩ := F.raised a n
  have hV := F.raised_reverse_ready hl hr
  have hU := hs.reverse_order hu hl hV
  have he := F.upper_transfer hr ht (by omega : n=sliceStart p s w j a+(v+2))
  exact hs.reverse_ratio hu (hV.trans hU) hV (ratio_majorant hV hU.le he (F.upper_cost hr))

theorem PairFrame.raised_reverse_budget (F : PairFrame p k s r w i j) (ha : 0 ≤ A)
    (hr : 2*i ≤ r)
    (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+(t+2))
    (he : ScoreBudget p k s (r-2*i) (r-i) (t+2) A B (reverseCost k (r-2*i))) :
    ScoreSlice.Pays k i j A B (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  obtain ⟨hp,_,_,_,hi⟩ := F.ranges
  exact ScoreSlice.of_excess (F.raised a n).2 (F.raised_reverse_excess hr hl ht)
    (raised_budget_allows hp F.ranges.2.1 ha hi hr ht he)

end Patterns.Weighted.AxisFlow
