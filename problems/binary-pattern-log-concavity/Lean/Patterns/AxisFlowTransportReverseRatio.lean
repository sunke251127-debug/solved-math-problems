import Patterns.AxisFlowTransportReverseCost

/-!
# The reverse excess on the common support

The strict reverse inequality forces two spare length units.
This puts the upper neighboring rates at nonnegative indices on both sides.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.reverse_excess (F : PairFrame p k s r w i j)
    (hk : 11 ≤ k) (hr : 2*i ≤ r)
    (hl : (rawSlice p s n r i a).reverse (rawSlice p s n w j a))
    (ht : n=sliceStart p s r i a+(t+2)) :
    let S := rawSlice p s n r i a
    let T := rawSlice p s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*reverseCost k (r-2*i))*(S.mid*T.mid) := by
  have hd := (F.distance a).1
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show sliceStart p s w j a+2 ≤ n by omega)
  obtain ⟨hs,hu⟩ := F.raw a n
  have hV := F.reverse_ready hl hr
  have hU := hs.reverse_order hu hl hV
  have he := F.upper_transfer hr ht (by omega : n=sliceStart p s w j a+(v+2))
  exact hs.reverse_ratio hu (hV.trans hU) hV (ratio_majorant hV hU.le he (F.upper_cost hk hr))

theorem PairFrame.reverse_budget (F : PairFrame p k s r w i j)
    (hk : 11 ≤ k) (hr : 2*i ≤ r)
    (hl : (rawSlice p s n r i a).reverse (rawSlice p s n w j a))
    (ht : n=sliceStart p s r i a+(t+2))
    (he : ScoreBudget p k s (r-2*i) (r-i) (t+2) A B (reverseCost k (r-2*i))) :
    ScoreSlice.Pays k i j A B (rawSlice p s n r i a) (rawSlice p s n w j a) := by
  obtain ⟨hp,_,_,_,hi⟩ := F.ranges
  exact ScoreSlice.of_excess (F.raw a n).2 (F.reverse_excess hk hr hl ht)
    (budget_allows hp hi hr ht he)

end Patterns.Weighted.AxisFlow
