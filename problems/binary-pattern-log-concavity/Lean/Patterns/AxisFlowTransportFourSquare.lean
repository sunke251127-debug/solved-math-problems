import Patterns.AxisFlowTransportTriangle

/-!
# A polynomial lower bound for four terms

Put X equal to the residual length plus one and Y equal to the product
of the score plus one and the width minus one. Two squares replace the
subdivision of the ratio X/Y.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem four_square (hx : 1 ≤ X) (hy : 238 ≤ Y) :
    400*Y^2*(X+1)*(X+2) ≤ (2500*X^2+775*Y*X)*(X+1)*(X+2)+
      145*Y^2*X*(X+2)+19*Y^3*X := by
  have hx' : 0 < X := by linarith
  have hy' : 0 < Y := by linarith
  have ha : 0 ≤ 5*X^2+1295*X-850 := by linarith only [hx,sq_nonneg X]
  have hb := sub_nonneg.mpr hx
  have hc := sub_nonneg.mpr hy
  have he : 0 ≤ 100*(10*X-Y)^2*(X+1)*(X+2)+
      Y*(19*X*(2*Y-15*X-120)^2+4*(Y-238)*(5*X^2+1295*X-850)+
        (X-1)*(825*(X-29)^2+335*X+228100)+112725) := by positivity
  linarith only [he]

theorem four_scalar (hx : 1 ≤ X) (hy : 238 ≤ Y) :
    2/25*Y^2 ≤ X^2*(1/2+31/200*Y/X+29/1000*Y^2/(X*(X+1))+
      19/5000*Y^3/(X*(X+1)*(X+2))) := by
  have hx' : 0 < X := by linarith
  have he : X^2*(1/2+31/200*Y/X+29/1000*Y^2/(X*(X+1))+
        19/5000*Y^3/(X*(X+1)*(X+2)))*(5000*(X+1)*(X+2)) =
      (2500*X^2+775*Y*X)*(X+1)*(X+2)+145*Y^2*X*(X+2)+19*Y^3*X := by
    field_simp <;> ring
  apply le_of_mul_le_mul_right _ (show 0 < 5000*(X+1)*(X+2) by positivity)
  rw [he]
  linarith only [four_square hx hy]

end Patterns.Weighted.AxisFlow
