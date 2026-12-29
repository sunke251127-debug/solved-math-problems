import Patterns.AxisFlowTransportSixthShort

/-!
# The remaining lengths by one completed square

For X at least five the rising product is at most 45/16 of X to
the fourth. The fourth-order term then combines with the additive constant.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem sixth_long_factors (hx : 5 ≤ X) :
    X*(X+1)*(X+2)*(X+3) ≤ 45/16*X^4 := by
  have hh := sub_nonneg.mpr hx
  rw [← sub_nonneg]
  obtain ⟨a,ha,he⟩ : ∃ a : ℝ, 0 ≤ a ∧ X=a+5 := ⟨X-5,hh,by ring⟩
  rw [he]
  ring_nf
  positivity

theorem sixth_long (hx : 5 ≤ X) (hh : 0 ≤ A)
    (he : 9/2000*Y^4 ≤ X*(X+1)*(X+2)*(X+3)*A) :
    16*Y^2 ≤ X^2*(A+40000) := by
  have hp : 0 < X := by linarith
  have ht : 1/625*Y^4 ≤ X^4*A := by
    linarith only [he,mul_le_mul_of_nonneg_right (sixth_long_factors hx) hh]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [ht,sq_nonneg (200*X^2-Y^2/25)]

end Patterns.Weighted.AxisFlow
