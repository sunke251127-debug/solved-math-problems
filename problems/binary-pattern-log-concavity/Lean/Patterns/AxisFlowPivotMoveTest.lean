import Patterns.AxisFlowPivotSevenLength
import Patterns.AxisFlowTransportHeadBudget

/-!
# Scale the full cost by the free capacity

The scaling factor in the preceding entry cancels the
added one in the comparison. This leaves the free capacity
as the coefficient of the squared length difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def scaledMove (p s q t : ℕ) (A : ℝ) : Prop :=
  (s:ℝ)*(q+1)*((p:ℝ)-2)^2*(2*(t:ℝ)+p+1)^2 ≤
    A*prevRate p s q t*((t:ℝ)+1)*(t+2)*(t+p-1)*(t+p)

set_option maxHeartbeats 800000 in
theorem scaled_move_cost (hp : 2 ≤ p) (hs : 1 ≤ s) (hk : k ≤ s)
    (he : scaledMove p s q t A) :
    moveCost t ((p:ℝ)-2) ≤ fullCost p k s q t (scoreLift s*A) := by
  apply move_test hp
  have hl : (k:ℝ)+1 ≤ scoreLift s*s := by
    rw [score_lift_mul hs]
    exact_mod_cast Nat.succ_le_succ hk
  unfold moveTest
  unfold scaledMove at he
  linarith only [mul_le_mul_of_nonneg_left he (score_lift_pos hs).le,
    mul_le_mul_of_nonneg_right hl
      (show 0 ≤ ((q:ℝ)+1)*((p:ℝ)-2)^2*(2*(t:ℝ)+p+1)^2 by positivity)]

theorem PairFrame.raised_move_pay (F : PairFrame p k s r w i j) (hp : 5 ≤ p)
    (ha : 0 ≤ A) (he : scaledMove p s (r-2*i) t A)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    ScoreSlice.Pays k i j A 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  obtain ⟨hp',hs,_,_,hi⟩ := F.ranges
  have hr := (F.raised_forward_range hl).1
  have hh := head_budget (by omega : 1 ≤ p) hi
    (mul_nonneg (score_lift_pos hs).le ha) k s (r-2*i) t
  rw [show r-2*i+i=r-i by omega] at hh
  refine ScoreSlice.of_excess (F.raised a n).2 ?_
    (exact_raised_allowance hp' hi (by omega) ht hh)
  exact (F.raised_move_excess hp hl ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scaled_move_cost hp' hs F.free he) (sq_nonneg _))
    (F.raised_middle hl ht).le)

end Patterns.Weighted.AxisFlow
