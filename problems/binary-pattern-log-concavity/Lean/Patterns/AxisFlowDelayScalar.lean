import Patterns.AxisFlowDelayExcess

/-!
# The three possible row offsets

Use the available slot count in the hit inequality.
After the shift by one, all three differences have
nonnegative coefficients in the slack variables.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

def compareSlots (X D J N : ℝ) : Prop :=
  (X+1)*(N+1-J)*(4*N+X+D)^2 ≤ 26*(N+1)^2*(X+D+J)*(X+2*D)

set_option maxHeartbeats 1500000 in
theorem left (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    compareSlots (x+1) (y+1) z (x+1+2*(y+1)+2*z-1) := by
  rw [compareSlots,← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 1500000 in
theorem middle (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    compareSlots (x+1) (y+1) z (x+1+2*(y+1)+2*z) := by
  rw [compareSlots,← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 1500000 in
theorem right (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    compareSlots (x+1) (y+1) z (x+1+2*(y+1)+2*z+1) := by
  rw [compareSlots,← sub_nonneg]
  ring_nf
  positivity

theorem scalar (hq : 1 ≤ X) (hd : 1 ≤ D) (hj : 0 ≤ L)
    (he : R=X+2*D+2*L-1 ∨ R=X+2*D+2*L ∨ R=X+2*D+2*L+1) :
    compareSlots X D L R := by
  have hx := sub_nonneg.mpr hq
  have hy := sub_nonneg.mpr hd
  rcases he with rfl|rfl|rfl
  · simpa only [sub_add_cancel] using left hx hy hj
  · simpa only [sub_add_cancel] using middle hx hy hj
  simpa only [sub_add_cancel] using right hx hy hj

end SlotDelay

end Patterns.Weighted.AxisFlow
