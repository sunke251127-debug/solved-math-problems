import Patterns.AxisFlowTransportNineMore

/-!
# The cubic estimate at width nine

The width-specific binomial coefficients are 36, 84, 126 and 126.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def nineTail (X Y : ℝ) := 126*(Y+3)+126*nineC X Y
def nineCore (X Y : ℝ) := 84*(Y+2)*(Y+3)+nineB X Y*nineTail X Y
def ninePoly (X Y : ℝ) := 36*(Y+1)*(Y+2)*(Y+3)+nineA X Y*nineCore X Y

theorem nine_tail_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ nineTail X Y := by
  unfold nineTail nineC
  linarith only [hx,hy]

theorem nine_core_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ nineCore X Y := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  rw [he,nineCore,nineB,nineTail,nineC]
  ring_nf
  positivity

theorem nine_combine (hx : 5 ≤ X) (hy : 0 ≤ Y)
    (ha : nineA X Y*A ≤ (Y+1)*B)
    (hb : nineB X Y*B ≤ (Y+2)*C)
    (hc : nineC X Y*C ≤ (Y+3)*D) :
    ninePoly X Y*A ≤ (Y+1)*(Y+2)*(Y+3)*(36*A+84*B+126*C+126*D) := by
  have h₁ := mul_le_mul_of_nonneg_left ha (nine_core_nn hx hy)
  have h₂ := mul_le_mul_of_nonneg_left hb (mul_nonneg (show 0 ≤ Y+1 by positivity)
    (nine_tail_nn hx hy))
  have h₃ := mul_le_mul_of_nonneg_left hc (show 0 ≤ (Y+1)*(Y+2) by positivity)
  unfold ninePoly nineCore nineTail
  unfold nineCore nineTail at h₁
  unfold nineTail at h₂
  linarith only [h₁,h₂,h₃]

end Patterns.Weighted.AxisFlow
