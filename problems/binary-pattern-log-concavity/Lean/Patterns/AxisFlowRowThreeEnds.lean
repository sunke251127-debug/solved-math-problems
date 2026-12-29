import Patterns.AxisFlowRowThreeSquare

/-!
# The two endpoints in the width-three Cassini bound

At an even center the absence of the initial edge removes
all loss. With the edge present, the last one of the four
binomial tests cancels as soon as the weight reaches one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem even_bound (hz : 1 ≤ m.z) (he : m.boundary=1) (hi : 1 ≤ i) (s n : ℕ) :
    3*(2*(i:ℝ)+3)*(m.z^i)^2*(shifted n s (3*i+3)*
      (shifted n s (3*i)+shifted n s (3*i+1)+shifted n s (3*i+2))) ≤ value m n (2*i+2) s^2 := by
  have hx := Fibre.shift_nn n s (3*i+1)
  have hy := Fibre.shift_nn n s (3*i+2)
  have hu := Fibre.shift_nn n s (3*i+3)
  have ha := m.hz
  have hb : m.z^i*(((i:ℝ)+1)*(shifted n s (3*i+1)+shifted n s (3*i+2)+shifted n s (3*i+3))+
      shifted n s (3*i+3)) ≤ value m n (2*i+2) s := by
    apply le_trans _ (marked_terms m he s n i)
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (le_mul_of_one_le_left hu hz)) (pow_nonneg ha _)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hb 2)
  linarith only [mul_le_mul_of_nonneg_left (even_square hi hx hy hu) (sq_nonneg (m.z^i)),
    mul_le_mul_of_nonneg_left (outer_product m n s (3*i))
      (by positivity : 0 ≤ 3*(2*(i:ℝ)+3)*(m.z^i)^2)]

theorem loss_odd (m : Model Z) (hi : 2*i ≤ s+1) (n : ℕ) :
    -m.z*(m.z^i)^2*(shifted n s (3*i)*shifted n s (3*i+3)) ≤
      Fibre.defect m 3 s n (2*i) 0 := by
  have h := Fibre.defect_even m 3 s n (Fibre.short_path (.inr rfl) m.hz) i 0 hi
  simp only [zero_add,Fibre.endpoint,show ∀ a, row m 3 s n 0 a=shifted n s a from fun _ => rfl] at h
  rw [show m.z^(2*i)=(m.z^i)^2 by rw [Nat.mul_comm 2 i,pow_mul]] at h
  linarith only [h,mul_nonneg (mul_nonneg (sq_nonneg (m.z^i)) (Fibre.shift_nn n s (3*i)))
    (mul_nonneg m.hb (Fibre.row_nn m 3 s n 1 (3*i)))]

end RowNewton

end Patterns.Weighted.AxisFlow
