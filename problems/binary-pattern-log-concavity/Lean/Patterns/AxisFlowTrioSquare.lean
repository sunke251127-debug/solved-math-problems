import Patterns.AxisFlowTrioPoly

/-!
# Square certificate for the forward bound

The first line covers degree five. The five remaining
squares leave nonnegative coefficients in both variables.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length SevenMoment

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Trio

def squares (u Y : ℝ) :=
  (257300*u+36440*Y)*Y^2*(u-92/125*Y)^2+
    3702589*(Y-18)^2+14186146*u*(u-17/20*Y+8)^2+
    2196994*Y*(u-3/2*Y+8)^2+4393612*u*Y*(u-9/20*Y+8)^2+
    3264990*Y^2*(u-12/25*Y+1)^2

theorem squares_nn (hu : 0 ≤ x) (hy : 0 ≤ Y) : 0 ≤ squares x Y := by
  unfold squares
  positivity

set_option maxHeartbeats 2000000 in
theorem square (hx : 5 ≤ X) (hy : 0 ≤ Y) :
    27/16*(X+1)^2*(2*Y+11)^2*(Y+3) ≤ (Y+9)*(Y+10)*poly X Y := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  rw [he,← sub_nonneg]
  apply le_trans (show 0 ≤ squares u Y/65536 from div_nonneg (squares_nn hu hy) (by norm_num))
  rw [← sub_nonneg]
  unfold squares poly innerPoly tailPoly firstWeight nextWeight lastWeight
  ring_nf
  positivity

theorem slots (hs : 4 ≤ s) (hq : 1 ≤ q) (hy : 0 ≤ Y) :
    27/4*(s:ℝ)*(q+1)*(2*Y+11)^2*(Y+3) ≤ (Y+9)*(Y+10)*poly ((s:ℝ)+q) Y := by
  apply le_trans _ (square (by exact_mod_cast (show 5 ≤ s+q by omega)) hy)
  linarith only [mul_nonneg (sq_nonneg ((s:ℝ)-(q+1)))
    (show 0 ≤ (2*Y+11)^2*(Y+3) by positivity)]

end Trio

end Patterns.Weighted.AxisFlow
