import Patterns.AxisFlowTransportFiveUpper

/-!
# A lower polynomial with three separate corrections

Apply each correction at the original slot count. A linear
combination of the three weighted estimates and two upper
estimates keeps the degree at four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def fiveTail (X Y : ℝ) := 5*(Y+3)+X-2

def fiveCore (X Y : ℝ) := 10*(Y+2)*(Y+3)+(X-1)*fiveTail X Y

def fivePoly (X Y : ℝ) :=
  X*(10*(Y+1)*(Y+2)*(Y+3)+X*fiveCore X Y) -
    fiveLoss 0 Y*fiveCore X Y-X*fiveLoss (1/2) (Y+1)*fiveTail X Y-
    X*(X-1)*fiveLoss (13/4) (Y+2)

set_option maxHeartbeats 600000 in
theorem five_combine (hx : 5 ≤ X) (hy : 0 ≤ Y)
    (h₁ : (X*X-fiveLoss 0 Y)*A ≤ X*(Y+1)*B)
    (h₂ : (X*(X-1)-fiveLoss (1/2) (Y+1))*B ≤ X*(Y+2)*C)
    (h₃ : (X*(X-2)-fiveLoss (13/4) (Y+2))*C ≤ X*(Y+3)*D)
    (h₄ : (Y+1)*B ≤ X*A) (h₅ : (Y+1)*(Y+2)*C ≤ X*(X-1)*A) :
    fivePoly X Y*A ≤ X*(Y+1)*(Y+2)*(Y+3)*(10*A+10*B+5*C+D) := by
  have ht : 0 ≤ fiveTail X Y := by unfold fiveTail; linarith only [hx,hy]
  have hc : 0 ≤ fiveCore X Y := by
    have hk : 0 ≤ X-1 := by linarith only [hx]
    unfold fiveCore
    positivity
  have ha := mul_le_mul_of_nonneg_right h₁ hc
  have hb := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (Y+1)*fiveTail X Y by positivity)
  have hd := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (Y+1)*(Y+2) by positivity)
  have he := mul_le_mul_of_nonneg_right h₄
    (mul_nonneg (five_loss_nn (by norm_num : (0:ℝ) ≤ 1/2) (by positivity : 0 ≤ Y+1)) ht)
  have hf := mul_le_mul_of_nonneg_right h₅
    (five_loss_nn (by norm_num : (0:ℝ) ≤ 13/4) (by positivity : 0 ≤ Y+2))
  unfold fivePoly
  unfold fiveCore at ha ⊢
  unfold fiveTail at ha hb he ⊢
  linarith only [ha,hb,hd,he,hf]

end Patterns.Weighted.AxisFlow
