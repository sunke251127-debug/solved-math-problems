import Patterns.AxisFlowPivotCases

/-!
# Carrying the old budgets through the lift

The preceding hit count only increases. The lower score
comparison is homogeneous, so its original factor also works.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem raised_budget_allows (hp : 2 ≤ p) (hs : 1 ≤ s) (ha : 0 ≤ A)
    (hi : 1 ≤ i) (hr : 2*i ≤ r) (ht : n=sliceStart p s r i a+t)
    (he : ScoreBudget p k s (r-2*i) (r-i) t A B x) :
    ScoreSlice.allowance k i A B x (raisedRaw p s n r i a) := by
  have h := budget_allows hp hi hr ht he
  have hh : (rawSlice p s n r i a).prev ≤ scoreLift s*(rawSlice p s n r i a).prev :=
    le_mul_of_one_le_left (Space.core_nn _ _ _ _ _ _) (score_lift_le hs)
  unfold ScoreSlice.allowance at h ⊢
  simp only [raisedRaw,ScoreSlice.raised]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl)

theorem PairFrame.raised_lower_transfer (F : PairFrame p k s r w i j)
    (hr : 2*i+1 ≤ r) (ht : n=sliceStart p s r i a+t) (hv : n=sliceStart p s w j a+v)
    (hy : 0 ≤ y) (he : scoreRate p (s-1) (r-2*i-1) t ≤ y*scoreRate p (s-1) (w-2*j-1) v) :
    (raisedRaw p s n r i a).lo*(raisedRaw p s n w j a).mid ≤
      y*((raisedRaw p s n w j a).lo*(raisedRaw p s n r i a).mid) := by
  have hm := mul_le_mul_of_nonneg_left (F.lower_transfer hr ht hv hy he) (score_lift_pos F.ranges.2.1).le
  simp only [raisedRaw,ScoreSlice.raised]
  linarith only [hm]

end Patterns.Weighted.AxisFlow
