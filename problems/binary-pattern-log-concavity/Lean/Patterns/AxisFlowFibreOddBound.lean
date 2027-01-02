import Patterns.AxisFlowFibreEvenSquare

/-!
# A relative error at every odd row from five on

Compare the endpoint loss with the square of the sum
of the two shortest single-tile placements.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem odd_bound (m : Model Z) (hi : 2 ≤ i) (hs : s ≤ 2*i+2)
    (hn : 2*i+1+s+1 ≤ n) :
    3*((2*(i:ℝ)+1)+1)*(m.z^i)^2*(shifted n s (2*i)*shifted n s (2*i+2)) ≤
      fixed m n (2*i+1) s ^ 2 := by
  let h := n-(2*i+1+s)
  have hh : 1 ≤ h := by unfold h; omega
  have hc := odd_binomial hi hh hs (show n=2*i+1+s+h by unfold h; omega)
  have hb := odd_terms m s n i 0
  rw [zero_add] at hb
  have hx := m.hz
  have hy := shift_nn n s (2*i+1)
  have hz := shift_nn n s (2*i+2)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hb 2)
  linarith only [mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (m.z^i)^2*((i:ℝ)+1) by positivity)]

theorem pay_defect (hz : 0 ≤ z) (ha : 0 ≤ A) (hab : A ≤ B)
    (he : 0 ≤ E) (hu : -z*D*E ≤ X) (hd : 0 ≤ D)
    (hp : B*D*E ≤ Y^2) :
    -z*Y^2 ≤ A*X := by
  have h := (mul_le_mul_of_nonneg_right hab (mul_nonneg hd he))
  linarith only [mul_le_mul_of_nonneg_left hu ha,
    mul_le_mul_of_nonneg_left h hz,mul_le_mul_of_nonneg_left hp hz]

end Fibre

end Patterns.Weighted.AxisFlow
