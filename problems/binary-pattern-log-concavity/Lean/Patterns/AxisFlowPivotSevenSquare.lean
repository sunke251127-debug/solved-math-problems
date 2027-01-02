import Patterns.AxisFlowPivotSevenPoly

/-!
# A sum of squares at the critical width

Shift the combined slot count by five. Three homogeneous
pieces of the resulting polynomial need separate squares.
The remaining coefficients are nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SevenMoment

def squares (u Y : ℝ) :=
  21/25*u*Y^2*(u-6/5*Y)^2+1/10*Y^3*(3/5*u-Y)^2+
    5*u*Y*(u-Y)^2+4*Y^2*(u-3/2*Y)^2+40*Y*(u-Y)^2

theorem squares_nn (hu : 0 ≤ x) (hy : 0 ≤ Y) : 0 ≤ squares x Y := by
  unfold squares
  positivity

set_option maxHeartbeats 1300000 in
theorem square (hx : 5 ≤ X) (hy : 0 ≤ Y) :
    3*(X+1)^2*(Y+4)^2*(Y+3) ≤ (Y+6)*(Y+7)*poly X Y := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  rw [he,← sub_nonneg]
  apply le_trans (squares_nn hu hy)
  rw [← sub_nonneg]
  unfold squares poly innerPoly tailPoly firstWeight nextWeight lastWeight
  ring_nf
  positivity

theorem slots (hs : 4 ≤ s) (hq : 1 ≤ q) (hy : 0 ≤ Y) :
    3*(s:ℝ)*(q+1)*(2*Y+8)^2*(Y+3) ≤ (Y+6)*(Y+7)*poly ((s:ℝ)+q) Y := by
  apply le_trans _ (square (by exact_mod_cast (show 5 ≤ s+q by omega)) hy)
  linarith only [mul_nonneg (sq_nonneg ((s:ℝ)-(q+1)))
    (show 0 ≤ (Y+4)^2*(Y+3) by positivity)]

end SevenMoment

end Patterns.Weighted.AxisFlow
