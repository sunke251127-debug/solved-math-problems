import Patterns.AxisFlowTransportShiftUpper

/-!
# Cost of the delayed upper comparison

The larger denominator is at most k+1. After accounting for
the delay, the square of the relative excess has coefficients
4 and 5.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem shift_scale_bound (hx : 0 < X) (hy : X+1 ≤ Y) (hl : 0 < L) (hu : Y ≤ L) :
    4/(X*Y)*(1+(X+Y)/(4*L))^2 ≤ (4+5*(X+1)/L)/(X*(X+1)) := by
  have hy' : 0 < Y := by linarith
  have h : (4*L+(X+Y))^2 ≤ 16*L^2+20*Y*L := by
    linarith only [pow_le_pow_left₀ (show 0 ≤ 4*L+(X+Y) by positivity)
      (show 4*L+(X+Y) ≤ 4*L+2*Y by linarith) 2,mul_le_mul_of_nonneg_right hu hy'.le]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ X+1 by positivity),
    mul_le_mul_of_nonneg_right hy (sq_nonneg L)]

theorem shift_upper_cost (hx : 0 < X) (hy : X+1 ≤ Y) (hl : 0 < L)
    (hu : Y ≤ L) (hd : Y-X ≤ 2*D) :
    (upperFactor X Y (4*L)-1)^2 ≤
      D^2*((4+5*(X+1)/L)/(X*(X+1)))*upperFactor X Y (4*L) := by
  have hy' : X ≤ Y := by linarith
  have hy0 := hx.trans_le hy'
  apply (upper_joined hx hy' (by positivity : 0 < 4*L)).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold upperFactor; positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (shift_scale_bound hx hy hl hu) (sq_nonneg D))
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr hy') hd 2
  have he := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh (mul_pos hx hy0).le)
    (sq_nonneg (1+(X+Y)/(4*L)))
  exact he.trans (le_of_eq (by ring))

def shiftPairCost (k q : ℕ) : ℝ :=
  (4+5*((q:ℝ)+2)/(k+1:ℝ))/(((q:ℝ)+1)*(q+2))

end Patterns.Weighted.AxisFlow
