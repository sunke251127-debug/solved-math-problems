import Patterns.AxisFlowTransportSixMore

/-!
# A common cubic for widths six through eight

Each coefficient is a lower bound for the corresponding
binomial weight divided by the square of p−2.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def sixTail (X Y : ℝ) := 15/16*(Y+3)+3/8*sixC X Y
def sixCore (X Y : ℝ) := 5/4*(Y+2)*(Y+3)+sixB X Y*sixTail X Y
def sixPoly (X Y : ℝ) := 7/9*(Y+1)*(Y+2)*(Y+3)+sixA X Y*sixCore X Y

theorem six_tail_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ sixTail X Y := by
  unfold sixTail sixC
  linarith only [hx,hy]

theorem six_core_nn (hx : 5 ≤ X) (hy : 0 ≤ Y) : 0 ≤ sixCore X Y := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=5+u := ⟨X-5,by linarith,by ring⟩
  rw [he,sixCore,sixB,sixTail,sixC]
  ring_nf
  positivity

theorem six_combine (hx : 5 ≤ X) (hy : 0 ≤ Y)
    (ha : sixA X Y*A ≤ (Y+1)*B)
    (hb : sixB X Y*B ≤ (Y+2)*C)
    (hc : sixC X Y*C ≤ (Y+3)*D) :
    sixPoly X Y*A ≤ (Y+1)*(Y+2)*(Y+3)*(7/9*A+5/4*B+15/16*C+3/8*D) := by
  have h₁ := mul_le_mul_of_nonneg_left ha (six_core_nn hx hy)
  have h₂ := mul_le_mul_of_nonneg_left hb (mul_nonneg (show 0 ≤ Y+1 by positivity)
    (six_tail_nn hx hy))
  have h₃ := mul_le_mul_of_nonneg_left hc (show 0 ≤ (Y+1)*(Y+2) by positivity)
  unfold sixPoly sixCore sixTail
  unfold sixCore sixTail at h₁
  unfold sixTail at h₂
  linarith only [h₁,h₂,h₃]

end Patterns.Weighted.AxisFlow
