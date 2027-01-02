import Patterns.AxisFlowPivotDirectSquare

/-!
# Retain the scale in the preceding coefficient

The raised slice multiplies both the lower entry and the previous
coefficient by the same factor. Keeping that factor in the budget
is useful at small scores.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem exact_raised_allowance (hp : 2 ≤ p) (hi : 1 ≤ i) (hr : 2*i ≤ r)
    (ht : n=sliceStart p s r i a+t)
    (he : ScoreBudget p k s (r-2*i) (r-i) t (scoreLift s*A) B x) :
    ScoreSlice.allowance k i A B x (raisedRaw p s n r i a) := by
  have h := budget_allows hp hi hr ht he
  simp only [ScoreSlice.allowance,raisedRaw,ScoreSlice.raised] at h ⊢
  linarith only [h]

end Patterns.Weighted.AxisFlow
