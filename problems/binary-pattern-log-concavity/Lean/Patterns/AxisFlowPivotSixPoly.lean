import Patterns.AxisFlowPivotSixStepsLast

/-!
# The quartic bound at width six

Three intermediate polynomials multiply moment inequalities.
Their signs follow after translating the total number of slots
by the minimum value five.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixMoment

def tailPoly (X Y : ℝ) := 6*(Y+4)+fourthWeight X Y
def lowerPoly (X Y : ℝ) := 15*(Y+3)*(Y+4)+tailPoly X Y*thirdWeight X Y
def innerPoly (X Y : ℝ) := 20*(Y+2)*(Y+3)*(Y+4)+lowerPoly X Y*secondWeight X Y
def poly (X Y : ℝ) := 15*(Y+1)*(Y+2)*(Y+3)*(Y+4)+innerPoly X Y*firstWeight X Y

theorem tail_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ tailPoly X Y := by
  unfold tailPoly fourthWeight
  linarith only [hx,hy]

theorem lower_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ lowerPoly X Y := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  rw [he]
  unfold lowerPoly tailPoly thirdWeight fourthWeight
  ring_nf
  positivity

theorem inner_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ innerPoly X Y := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  rw [he]
  unfold innerPoly lowerPoly tailPoly secondWeight thirdWeight fourthWeight
  ring_nf
  positivity

set_option maxHeartbeats 800000 in
theorem combine (hx : 5 ≤ X) (hy : 0 ≤ Y)
    (ha : firstWeight X Y*A ≤ (Y+1)*B)
    (hb : secondWeight X Y*B ≤ (Y+2)*C)
    (hc : thirdWeight X Y*C ≤ (Y+3)*D)
    (hd : fourthWeight X Y*D ≤ (Y+4)*E) :
    poly X Y*A ≤ (Y+1)*(Y+2)*(Y+3)*(Y+4)*(15*A+20*B+15*C+6*D+E) := by
  have h₁ := mul_le_mul_of_nonneg_left ha (inner_nn hx hy)
  have h₂ := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (show 0 ≤ Y+1 by positivity) (lower_nn hx hy))
  have h₃ := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (show 0 ≤ (Y+1)*(Y+2) by positivity) (tail_nn hx hy))
  have h₄ := mul_le_mul_of_nonneg_left hd (show 0 ≤ (Y+1)*(Y+2)*(Y+3) by positivity)
  unfold poly innerPoly lowerPoly tailPoly
  unfold innerPoly lowerPoly tailPoly at h₁
  unfold lowerPoly tailPoly at h₂
  unfold tailPoly at h₃
  linarith only [h₁,h₂,h₃,h₄]

end SixMoment

end Patterns.Weighted.AxisFlow
