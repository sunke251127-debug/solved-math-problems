import Patterns.AxisFlowTransportElevenFirst

/-!
# The exact first four coefficients at width ten

Use the binomial weights before normalizing by the width
offset. The three affine estimates remain valid at ten.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def tenTail (X Y : ℝ) := 210*(Y+3)+252*momentC X Y
def tenCore (X Y : ℝ) := 120*(Y+2)*(Y+3)+momentB X Y*tenTail X Y
def tenPoly (X Y : ℝ) := 45*(Y+1)*(Y+2)*(Y+3)+momentA X Y*tenCore X Y

theorem ten_tail_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ tenTail X Y := by
  unfold tenTail momentC
  linarith only [hx,hy]

theorem ten_core_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ tenCore X Y := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  rw [he,tenCore,momentB,tenTail,momentC]
  ring_nf
  positivity

theorem ten_combine (hx : 5 ≤ X) (hy : 0 ≤ Y)
    (ha : momentA X Y*A ≤ (Y+1)*B)
    (hb : momentB X Y*B ≤ (Y+2)*C)
    (hc : momentC X Y*C ≤ (Y+3)*D) :
    tenPoly X Y*A ≤ (Y+1)*(Y+2)*(Y+3)*(45*A+120*B+210*C+252*D) := by
  have h₁ := mul_le_mul_of_nonneg_left ha (ten_core_nn hx hy)
  have h₂ := mul_le_mul_of_nonneg_left hb (mul_nonneg (show 0 ≤ Y+1 by positivity)
    (ten_tail_nn hx hy))
  have h₃ := mul_le_mul_of_nonneg_left hc (show 0 ≤ (Y+1)*(Y+2) by positivity)
  unfold tenPoly tenCore tenTail
  unfold tenCore tenTail at h₁
  unfold tenTail at h₂
  linarith only [h₁,h₂,h₃]

end Patterns.Weighted.AxisFlow
