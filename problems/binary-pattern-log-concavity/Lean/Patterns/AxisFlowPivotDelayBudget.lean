import Patterns.AxisFlowPivotDelayExcess
import Patterns.AxisFlowTransportShiftBudget

/-!
# A sufficient condition for the reverse comparison

At width six or more the lower bound for the preceding
coefficient meets the required threshold for every offset.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem scaled_shift_budget (hk : 4 ≤ k) (hs : k ≤ s) (hu : s ≤ k+1)
    (hm : k+1+q ≤ 2*(m+1)) (hw : 10 ≤ A*prevRate p s q t) :
    ScoreBudget p k s q m t (scoreLift s*A) 0 (shiftPairCost k q) := by
  have hh := score_lift_pos (by omega : 1 ≤ s)
  rw [ScoreBudget,shift_cost_mul]
  linarith only [mul_le_mul_of_nonneg_right (scaled_shift_slots hk hs hu hm)
      (show 0 ≤ (k:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left hw (show 0 ≤ scoreLift s*((k:ℝ)+1)*(m+1) by positivity)]

theorem PairFrame.scaled_reverse (F : PairFrame p k s r w i j)
    (hp : 5 ≤ p) (hr : 2*i ≤ r)
    (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+(t+2))
    (hw : 10 ≤ A*prevRate p s (r-2*i) (t+2)) :
    ScoreSlice.Pays k i j A 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  have hi := F.ranges.2.2.2.2
  have hh := F.left
  exact ScoreSlice.of_excess (F.raised a n).2 (F.scaled_shift_excess hp hr hl ht)
    (exact_raised_allowance (by omega) hi hr ht
      (scaled_shift_budget F.score F.free F.free_le (by omega) hw))

theorem PairFrame.six_reverse (F : PairFrame p k s r w i j)
    (hp : 6 ≤ p) (hr : 2*i ≤ r)
    (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a)) :
    ScoreSlice.Pays k i j (1/3) 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (F.raised_reverse_range hl).2.1
  apply F.scaled_reverse (by omega) hr hl (by omega : n=sliceStart p s r i a+(t+2))
  have hx : 6 ≤ (p:ℝ) := by exact_mod_cast hp
  linarith only [pow_le_pow_left₀ (by norm_num) hx 2,
    shift_previous (by omega : 5 ≤ p) (F.score.trans F.free) (r-2*i) (t+2)]

end Patterns.Weighted.AxisFlow
