import Patterns.AxisFlowTransportSmallRows

/-!
# A quadratic in the score scale

Clear the two shifted denominators. On the short interval the negative
coefficient is covered by the leading term alone. From four onward
the discriminant is nonpositive after translating the variable.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def smallLinear (X : ℝ) : ℝ := 53*X^2+231*X+250

theorem small_discriminant (hx : 4 ≤ X) :
    smallLinear X^2 ≤ 10400*X^2*(X+1)*(X+2) := by
  obtain ⟨a,ha,he⟩ : ∃ a : ℝ, 0 ≤ a ∧ X=4+a :=
    ⟨X-4,by linarith,by ring⟩
  rw [smallLinear,he,← sub_nonneg]
  ring_nf
  positivity

theorem small_quadratic (hx : 1 ≤ X) (hy : 115 ≤ Y) :
    smallLinear X*Y ≤ 520*X*(X+1)*(X+2)+5*X*Y^2 := by
  have hx' : 0 < X := by linarith
  have hy' : 0 < Y := by linarith
  rcases le_total X 4 with h|h
  · have he : smallLinear X ≤ 5*X*Y := by
      rw [smallLinear]
      linarith only [mul_le_mul_of_nonneg_left hy hx'.le,
        mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h),hx]
    linarith only [mul_le_mul_of_nonneg_right he hy'.le,show 0 ≤ X*(X+1)*(X+2) by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < 20*X by positivity)
  linarith only [sq_nonneg (10*X*Y-smallLinear X),small_discriminant h]

theorem small_scalar (hx : 1 ≤ X) (hy : 115 ≤ Y) :
    1/32*Y^2 ≤ X^2*smallValue X Y := by
  have hx' : 0 < X := by linarith
  have h := mul_le_mul_of_nonneg_right (small_quadratic hx hy) (show 0 ≤ Y by linarith)
  have he : X^2*smallValue X Y*(4000*(X+1)*(X+2)) =
      (2000*X^2+520*Y*X)*(X+1)*(X+2)+72*Y^2*X*(X+2)+5*Y^3*X := by
    unfold smallValue
    field_simp <;> ring
  rw [smallLinear] at h
  apply le_of_mul_le_mul_right _ (show 0 < 4000*(X+1)*(X+2) by positivity)
  rw [he]
  linarith only [h,show 0 ≤ X^2*(X+1)*(X+2) by positivity]

end Patterns.Weighted.AxisFlow
