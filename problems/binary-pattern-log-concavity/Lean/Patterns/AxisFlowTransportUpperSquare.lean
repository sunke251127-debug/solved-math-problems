import Patterns.AxisFlowTransportUpperTransfer

/-!
# A square estimate without square roots

Expand the numerator of the reverse excess before squaring.
The two discarded terms are nonnegative multiples of squares.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem upper_factor_linear (hx : 0 < X) (hxy : X ≤ Y) (hl : 0 < L) :
    0 ≤ upperFactor X Y L-1 ∧
    upperFactor X Y L-1 ≤ (Y-X)/X*(1+2*Y/L)*(1+(Y-X)/L) := by
  have hh := sub_nonneg.mpr hxy
  have hy := hx.trans_le hxy
  have he : 1 ≤ Y/X := (one_le_div hx).mpr hxy
  constructor
  · exact sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le he
      (one_le_pow₀ (le_add_of_nonneg_right (div_nonneg hh hl.le))))
  unfold upperFactor
  rw [← sub_nonneg]
  convert (show 0 ≤ (Y-X)^2*(L+Y)/(X*L^2) by positivity) using 1
  field_simp <;> ring

theorem upper_factor_square (hx : 0 < X) (hxy : X ≤ Y) (hl : 0 < L) :
    (upperFactor X Y L-1)^2 ≤ (Y-X)^2/(X*Y)*(1+2*Y/L)^2*upperFactor X Y L := by
  obtain ⟨h1,h2⟩ := upper_factor_linear hx hxy hl
  have hy := hx.trans_le hxy
  convert pow_le_pow_left₀ h1 h2 2 using 1
  unfold upperFactor
  field_simp <;> ring

end Patterns.Weighted.AxisFlow
