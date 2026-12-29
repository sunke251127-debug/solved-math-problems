import Patterns.AxisFlowTransportFiveFloor

/-!
# Polynomial tests up to the last three lengths

Writing X = s+q and Y = t, the interior has two cones based at
(5,1). The adjacent integer line X = Y+3 has a separate expansion.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def FiveMiddle (X Y : ℝ) : Prop :=
  45*X*(X+1)*(X+3)*(Y+3)^3 ≤ 4*fivePoly X Y*(Y+4)*(Y+5)

set_option maxHeartbeats 1800000 in
theorem five_dense {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    FiveMiddle (5+u+4*v) (1+v) := by
  rw [FiveMiddle,← sub_nonneg]
  unfold fivePoly fiveCore fiveTail fiveLoss
  ring_nf
  positivity

set_option maxHeartbeats 1800000 in
theorem five_sparse {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    FiveMiddle (5+4*u+v) (1+u+v) := by
  rw [FiveMiddle,← sub_nonneg]
  unfold fivePoly fiveCore fiveTail fiveLoss
  ring_nf
  positivity

set_option maxHeartbeats 1200000 in
theorem five_last {u : ℝ} (hu : 0 ≤ u) : FiveMiddle (5+u) (2+u) := by
  rw [FiveMiddle,← sub_nonneg]
  unfold fivePoly fiveCore fiveTail fiveLoss
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
