import Patterns.AxisFlowFibreOddBound

/-!
# A relative error at every marked even row from four on

Log-concavity replaces the product of the outer binomial
tests by the middle square. For four slots use the extra
shortest placement before squaring.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem marked_square (hz : 1 ≤ m.z) (he : m.boundary=1) (hi : 1 ≤ i)
    (ht : 2*shifted n s (2*i+1) ≤ (2*(i:ℝ)+5)*shifted n s (2*i+2)) :
    3*(2*(i:ℝ)+3)*(m.z^i)^2*(shifted n s (2*i+1)*
      (shifted n s (2*i+1)+shifted n s (2*i+2))) ≤ fixed m n (2*i+2) s^2 := by
  have ha := m.hz
  rcases eq_or_lt_of_le hi with h | h
  · subst i
    norm_num at ht ⊢
    have hx := shift_nn n s 3
    have hy := shift_nn n s 4
    have hb := (fourth_credit hx ht m.z).trans (marked_fourth m he s n)
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hb 2)
    linarith only [mul_le_mul_of_nonneg_left (fourth_square hx ht) (sq_nonneg m.z)]
  · have hx := shift_nn n s (2*i+1)
    have hy := shift_nn n s (2*i+2)
    have hb : m.z^i*(((i:ℝ)+1)*(shifted n s (2*i+1)+shifted n s (2*i+2))+
        (1+((i:ℝ)+1)*(i+2)/2)*shifted n s (2*i+2)) ≤ fixed m n (2*i+2) s := by
      apply le_trans _ (marked_even m he s n i)
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add hz le_rfl) hy))
        (pow_nonneg m.hz _)
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hb 2)
    linarith only [mul_le_mul_of_nonneg_left (retained_square h hx ht) (sq_nonneg (m.z^i))]

theorem even_bound (hz : 1 ≤ m.z) (he : m.boundary=1) (hi : 1 ≤ i)
    (hs : s ≤ 2*i+3) (hn : 2*i+2+s+1 ≤ n) :
    3*(2*(i:ℝ)+3)*(m.z^i)^2*(shifted n s (2*i+2)*
      (shifted n s (2*i)+shifted n s (2*i+1))) ≤ fixed m n (2*i+2) s^2 := by
  let h := n-(2*i+1+s)
  have hh : 2 ≤ h := by unfold h; omega
  have hx : n=2*i+1+s+h := by unfold h; omega
  apply le_trans _ (marked_square hz he hi (even_binomial hx hh hs))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [shift_lc hx (by omega)]

end Fibre

end Patterns.Weighted.AxisFlow
