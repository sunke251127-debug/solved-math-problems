import Patterns.AxisFlowTransportMomentWidth

/-!
# A two-variable polynomial for the prefix estimate

Combine the three inequalities from right to left. The partial
multipliers stay nonnegative even when an individual affine
lower bound has become negative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def momentTail (X Y : ℝ) := 4*(Y+3)+11/2*momentC X Y
def momentCore (X Y : ℝ) := 2*(Y+2)*(Y+3)+momentB X Y*momentTail X Y
def momentPoly (X Y : ℝ) :=
  1/2*(Y+1)*(Y+2)*(Y+3)+momentA X Y*momentCore X Y

theorem moment_tail_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ momentTail X Y := by
  unfold momentTail momentC
  linarith only [hx,hy]

theorem moment_core_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ momentCore X Y := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  rw [he,momentCore,momentB,momentTail,momentC]
  ring_nf
  positivity

theorem moment_combine (hx : 5 ≤ X) (hy : 0 ≤ Y)
    (ha : momentA X Y*A ≤ (Y+1)*B)
    (hb : momentB X Y*B ≤ (Y+2)*C)
    (hc : momentC X Y*C ≤ (Y+3)*D) :
    momentPoly X Y*A ≤ (Y+1)*(Y+2)*(Y+3)*(1/2*A+2*B+4*C+11/2*D) := by
  have h₁ := mul_le_mul_of_nonneg_left ha (moment_core_nn hx hy)
  have h₂ := mul_le_mul_of_nonneg_left hb (mul_nonneg (show 0 ≤ Y+1 by positivity)
    (moment_tail_nn hx hy))
  have h₃ := mul_le_mul_of_nonneg_left hc (show 0 ≤ (Y+1)*(Y+2) by positivity)
  unfold momentPoly momentCore momentTail
  unfold momentCore momentTail at h₁
  unfold momentTail at h₂
  linarith only [h₁,h₂,h₃]

end Patterns.Weighted.AxisFlow
