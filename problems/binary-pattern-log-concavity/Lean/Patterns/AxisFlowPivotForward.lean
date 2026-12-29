import Patterns.AxisFlowPivotBudget

/-!
# Forward pairs with a positive intercept

Compare the two ratios on the lower side. The same bound on
the difference of the starting lengths pays for the distortion.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.raised_forward_distortion (F : PairFrame p k s r w i j)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+t) (hv : n=sliceStart p s w j a+v) :
    let S := raisedRaw p s n r i a
    let T := raisedRaw p s n w j a
    (S.lo*T.mid-T.lo*S.mid)^2 ≤
      (((i:ℝ)-j)^2*forwardCost p t)*((S.lo*T.mid)*(T.lo*S.mid)) := by
  obtain ⟨hs,hu⟩ := F.raised a n
  have hp := F.width
  have hk := F.score
  have hx := F.free
  have hh := F.left_le
  have hr := (F.raised_forward_range hl).1
  have hj := F.lt
  have hrw := F.near
  obtain ⟨h1,h2⟩ := F.length_bounds ht hv
  have hV := F.raised_forward_ready hl (by omega)
  have hU := hs.forward_order hu hl hV
  exact (score_rate_distortion (by omega : 1 ≤ p) (by omega : 1 ≤ s-1)
    (by omega : r-2*i-1+2*i ≤ s-1+1) h1 h2 (by omega : r-2*i-1 ≤ w-2*j-1)
    hV hU.le (fun _ => F.raised_lower_transfer hr ht hv)).trans
    (mul_le_mul_of_nonneg_right (F.length_cost ht hv) (mul_nonneg (hV.trans hU).le hV.le))

theorem PairFrame.raised_forward_excess (F : PairFrame p k s r w i j)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    let S := raisedRaw p s n r i a
    let T := raisedRaw p s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*forwardCost p t)*(S.mid*T.mid) := by
  have hd := (F.distance a).1
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show sliceStart p s w j a ≤ n by omega)
  obtain ⟨hs,hu⟩ := F.raised a n
  have hV := F.raised_forward_ready hl (by omega)
  exact hs.forward_ratio hu (hV.trans (hs.forward_order hu hl hV)) hV
    (F.raised_forward_distortion hl ht hv)

theorem PairFrame.raised_forward_budget (F : PairFrame p k s r w i j) (ha : 0 ≤ A)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+t)
    (he : ScoreBudget p k s (r-2*i) (r-i) t A B (forwardCost p t)) :
    ScoreSlice.Pays k i j A B (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  obtain ⟨hp,_,_,_,hi⟩ := F.ranges
  have hr := (F.raised_forward_range hl).1
  exact ScoreSlice.of_excess (F.raised a n).2 (F.raised_forward_excess hl ht)
    (raised_budget_allows hp F.ranges.2.1 ha hi (by omega) ht he)

end Patterns.Weighted.AxisFlow
