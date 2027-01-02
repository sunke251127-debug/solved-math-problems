import Patterns.AxisFlowTransportUpperCost

/-!
# The sum of the two unused slot counts

A sharper comparison keeps the two unused slot counts distinct.
Their sum is at most twice the score scale even at the initial
scores. The linear estimate has a square as its exact remainder.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem upper_joined (hx : 0 < X) (hxy : X ≤ Y) (hl : 0 < L) :
    (upperFactor X Y L-1)^2 ≤ (Y-X)^2/(X*Y)*(1+(X+Y)/L)^2*upperFactor X Y L := by
  have hy := hx.trans_le hxy
  have hh : upperFactor X Y L-1 ≤ (Y-X)/X*(1+(X+Y)/L)*(1+(Y-X)/L) := by
    rw [← sub_nonneg]
    unfold upperFactor
    convert (show 0 ≤ (Y-X)^2/L^2 by positivity) using 1
    field_simp <;> ring
  convert pow_le_pow_left₀ (upper_factor_linear hx hxy hl).1 hh 2 using 1
  unfold upperFactor
  field_simp <;> ring

theorem joined_scale (hx : 0 < X) (hy : X+1 ≤ Y) (hl : 0 < L) (hu : X+Y ≤ 2*L) :
    9/(X*Y)*(1+(X+Y)/L)^2 ≤ (9+75*(X+1)/L)/(X*(X+1)) := by
  have hy' : 0 < Y := by linarith
  have h : (L+(X+Y))^2 ≤ L^2+8*Y*L := by
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ X+Y by positivity),
      mul_le_mul_of_nonneg_right hy hl.le,hl]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ X+1 by positivity),
    mul_le_mul_of_nonneg_right hy (sq_nonneg L),show 0 ≤ Y*(X+1)*L by positivity]

theorem joined_cost (hx : 0 < X) (hy : X+1 ≤ Y) (hl : 0 < L)
    (hu : X+Y ≤ 2*L) (hd : Y-X ≤ 3*D) :
    (upperFactor X Y L-1)^2 ≤ D^2*((9+75*(X+1)/L)/(X*(X+1)))*upperFactor X Y L := by
  have hy' : X ≤ Y := by linarith
  have hy0 := hx.trans_le hy'
  apply (upper_joined hx hy' hl).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold upperFactor; positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (joined_scale hx hy hl hu) (sq_nonneg D))
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr hy') hd 2
  have he := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh (mul_pos hx hy0).le)
    (sq_nonneg (1+(X+Y)/L))
  exact he.trans (le_of_eq (by ring))

end Patterns.Weighted.AxisFlow
