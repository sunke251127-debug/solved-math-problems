import Patterns.AxisFlowTransportUpperSquare

/-!
# A uniform cost for the reverse comparison

When the central score is at least eleven, the upper slot factor is
at most thirteen twelfths of the scale. Keep the dependence on the lower slot count.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem upper_factor_scale (hx : 0 < X) (hy : X+1 ≤ Y) (hl : 0 < L)
    (hu : 12*Y ≤ 13*L) :
    9/(X*Y)*(1+2*Y/L)^2 ≤ (9+75*(X+1)/L)/(X*(X+1)) := by
  have hy' : 0 < Y := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hy (sq_nonneg L),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ Y*(X+1) by positivity)]

theorem upper_factor_cost (hx : 0 < X) (hy : X+1 ≤ Y) (hl : 0 < L)
    (hu : 12*Y ≤ 13*L) (hd : Y-X ≤ 3*D) :
    (upperFactor X Y L-1)^2 ≤ D^2*((9+75*(X+1)/L)/(X*(X+1)))*upperFactor X Y L := by
  have hy' : X ≤ Y := by linarith
  have hy0 := hx.trans_le hy'
  apply (upper_factor_square hx hy' hl).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold upperFactor; positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (upper_factor_scale hx hy hl hu) (sq_nonneg D))
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr hy') hd 2
  have he := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh (mul_pos hx hy0).le)
    (sq_nonneg (1+2*Y/L))
  exact he.trans (le_of_eq (by ring))

def reverseCost (k q : ℕ) : ℝ :=
  (9+75*((q:ℝ)+2)/(k+1:ℝ))/(((q:ℝ)+1)*(q+2))

end Patterns.Weighted.AxisFlow
