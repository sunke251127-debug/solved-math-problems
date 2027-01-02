import Patterns.AxisFlowTrioFirst

/-!
# A square for each parity at width three

The endpoint product is bounded by the product of the
two inner coefficients. With a nonzero boundary the
multiplicities 1, 2 and 3 give an exact square remainder.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv RowNewton

variable {p k r s i j n a b t u d K P : ℕ} {e : Bool} {Z z x y w A B C M L D : ℝ}
  {m : Model Z} {c : Center}

namespace Trio

theorem odd_square (m : Model Z) (n s i : ℕ) :
    4*((i:ℝ)+1)^2*(m.z^i)^2*(shifted n s (3*i)*shifted n s (3*i+3)) ≤
      value m n (2*i+1) s^2 := by
  have hx := Fibre.shift_nn n s (3*i+1)
  have hy := Fibre.shift_nn n s (3*i+2)
  have hz := m.hz
  have hb := odd_terms m s n i 0
  rw [zero_add] at hb
  have ht := le_add_of_nonneg_right (a:=shifted n s (3*i+1)+shifted n s (3*i+2))
    (Fibre.shift_nn n s (3*i+3))
  apply le_trans _ (pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left ht (by positivity)).trans hb) 2)
  linarith only [mul_le_mul_of_nonneg_left (outer_product m n s (3*i))
    (show 0 ≤ 4*((i:ℝ)+1)^2*(m.z^i)^2 by positivity),
    sq_nonneg (m.z^i*((i:ℝ)+1)*(shifted n s (3*i+1)-shifted n s (3*i+2)))]

theorem even_square (he : m.boundary=1) (n s i : ℕ) :
    8*((i:ℝ)+1)^2*(m.z^i)^2*(shifted n s (3*i+3)*
      (shifted n s (3*i)+shifted n s (3*i+1)+shifted n s (3*i+2))) ≤
      value m n (2*i+2) s^2 := by
  have hx := Fibre.shift_nn n s (3*i+1)
  have hy := Fibre.shift_nn n s (3*i+2)
  have hu := Fibre.shift_nn n s (3*i+3)
  have hz := m.hz
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (boundary_terms he n s i) 2)
  linarith only [mul_le_mul_of_nonneg_left (outer_product m n s (3*i))
    (show 0 ≤ 8*((i:ℝ)+1)^2*(m.z^i)^2 by positivity),
    sq_nonneg (m.z^i*((i:ℝ)+1)*(shifted n s (3*i+1)-2*shifted n s (3*i+2)-
      shifted n s (3*i+3))),sq_nonneg (m.z^i*((i:ℝ)+1)*shifted n s (3*i+3))]

end Trio

end Patterns.Weighted.AxisFlow
