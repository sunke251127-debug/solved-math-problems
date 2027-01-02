import Patterns.AxisFlowTransportMoveSquare

/-!
# A scalar test for all interior forward pairs

The test depends on the two slot counts, the free order and
one length. Neither the shift count nor the second length
occurs in it.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def MoveBudget (p k s : ℕ) (A : ℝ) : Prop :=
  ∀ q t : ℕ, 1 ≤ q → q+1 ≤ k → moveCost t ((p:ℝ)-2) ≤ fullCost p k s q t A

theorem PairFrame.move_pay (F : PairFrame p k s r w i j) (hp : 5 ≤ p) (hu : p ≤ 8)
    (ha : 0 ≤ A) (he : MoveBudget p k s A)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    ScoreSlice.Pays k i j A 0 (rawSlice p s n r i a) (rawSlice p s n w j a) := by
  have hr := (F.forward_range hl).1
  have hi : 1 ≤ i := F.ranges.2.2.2.2
  have hb := F.left_le
  have hh := head_budget (by omega : 1 ≤ p) hi ha k s (r-2*i) t
  rw [show r-2*i+i=r-i by omega] at hh
  refine ScoreSlice.of_excess (F.raw a n).2 ?_
    (budget_allows (by omega) hi (by omega) ht hh)
  exact (F.move_excess hp hu hl ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (he (r-2*i) t (by omega) (by omega)) (sq_nonneg _))
    (F.direct_middle hl ht).le)

end Patterns.Weighted.AxisFlow
