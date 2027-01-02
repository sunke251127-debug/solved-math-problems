import Patterns.AxisFlowOctRatio

/-!
# Three polynomial comparisons for the forward estimate

Split at three quarters and at one times the excess slot
count. The last comparison uses one nonnegative square.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace EightNine

set_option maxHeartbeats 3200000 in
theorem short (hu : 0 ≤ x) (hv : 0 ≤ y) :
    check (5+x+4*y) (3*y) := by
  rw [check,← sub_nonneg]
  unfold poly innerPoly lowerPoly tailPoly firstWeight secondWeight thirdWeight fourthWeight
  ring_nf
  positivity

set_option maxHeartbeats 3200000 in
theorem middle (hu : 0 ≤ x) (hv : 0 ≤ y) :
    check (5+4*x+y) (3*x+y) := by
  rw [check,← sub_nonneg]
  unfold poly innerPoly lowerPoly tailPoly firstWeight secondWeight thirdWeight fourthWeight
  ring_nf
  positivity

set_option maxHeartbeats 3200000 in
theorem long (hu : 0 ≤ x) (hv : 0 ≤ y) :
    check (5+x) (x+y) := by
  rw [check,← sub_nonneg]
  apply le_trans (show 0 ≤ 15500000*(1+y)*(y-1)^2 by positivity)
  rw [← sub_nonneg]
  unfold poly innerPoly lowerPoly tailPoly firstWeight secondWeight thirdWeight fourthWeight
  ring_nf
  positivity

end EightNine

end Patterns.Weighted.AxisFlow
