import Patterns.AxisFlowPivotMomentWeights

/-!
# An explicit lower polynomial

Group the terms from the right. The grouped factors remain
nonnegative even if an individual step has a negative coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideMoment

def tailPoly (X Y : ℝ) := 191/16*(Y+3)+267/8*lastWeight X Y
def innerPoly (X Y : ℝ) := 51/16*(Y+2)*(Y+3)+nextWeight X Y*tailPoly X Y
def poly (X Y : ℝ) :=
  1/2*(Y+1)*(Y+2)*(Y+3)+firstWeight X Y*innerPoly X Y

theorem tail_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ tailPoly X Y := by
  unfold tailPoly lastWeight
  linarith only [hx,hy]

theorem core_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ innerPoly X Y := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  rw [he,innerPoly,nextWeight,tailPoly,lastWeight]
  ring_nf
  positivity

theorem combine (hx : 5 ≤ X) (hy : 0 ≤ Y)
    (ha : firstWeight X Y*A ≤ (Y+1)*B)
    (hb : nextWeight X Y*B ≤ (Y+2)*C)
    (hc : lastWeight X Y*C ≤ (Y+3)*D) :
    poly X Y*A ≤ (Y+1)*(Y+2)*(Y+3)*(1/2*A+51/16*B+191/16*C+267/8*D) := by
  have h₁ := mul_le_mul_of_nonneg_left ha (core_nn hx hy)
  have h₂ := mul_le_mul_of_nonneg_left hb (mul_nonneg (show 0 ≤ Y+1 by positivity)
    (tail_nn hx hy))
  have h₃ := mul_le_mul_of_nonneg_left hc (show 0 ≤ (Y+1)*(Y+2) by positivity)
  unfold poly innerPoly tailPoly
  unfold innerPoly tailPoly at h₁
  unfold tailPoly at h₂
  linarith only [h₁,h₂,h₃]

end WideMoment

end Patterns.Weighted.AxisFlow
