import Patterns.AxisFlowFibreTerms

/-!
# One ordinary pair at minimum delay

In the even row retain the all-double term and the term
having two shortest ordinary tiles. Their multiplicities
are one and the triangular number, respectively.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem even_terms (m : Model Z) (s n i a : ℕ) :
    m.z^i*(m.z+((i:ℝ)+1)*(i+2)/2)*shifted n s (a+(2*i+2)) ≤
      row m 2 s n (2*i+2) a := by
  induction i generalizing a with
  | zero =>
    rw [show 2*0=0 by rfl,row_step,row_one,row_zero]
    simp only [pow_zero,Nat.cast_zero,zero_add,one_mul]
    linarith only [row_nn m 2 s n 1 (a+2),shift_nn n s (a+3),
      mul_nonneg m.hb (shift_nn n s (a+1))]
  | succ i ih =>
    have hx := odd_terms m s n (i+1) (a+1)
    have hy := mul_le_mul_of_nonneg_left (ih (a+2)) m.hz
    rw [show a+2+(2*i+2)=a+(2*(i+1)+2) by omega] at hy
    rw [show a+1+2*(i+1)+1=a+(2*(i+1)+2) by omega,Nat.cast_succ,pow_succ] at hx
    rw [row_step,Nat.cast_succ,pow_succ]
    rw [show 2*(i+1)=2*i+2 by omega] at hx hy ⊢
    have hz := m.hz
    linarith only [hx,hy,row_nn m 2 s n (2*i+2+1) (a+2),
      mul_nonneg (show 0 ≤ m.z^i*m.z*((i:ℝ)+1+1) by positivity) (shift_nn n s (a+1+(2*i+2)+2))]

theorem marked_even (m : Model Z) (he : m.boundary=1) (s n i : ℕ) :
    m.z^i*(((i:ℝ)+1)*(shifted n s (2*i+1)+shifted n s (2*i+2))+
      (m.z+((i:ℝ)+1)*(i+2)/2)*shifted n s (2*i+2)) ≤ fixed m n (2*i+2) s := by
  have hl := even_terms (Weighted.bare m) s n i 0
  have hr := odd_terms (Weighted.bare m) s n i 0
  simp only [zero_add,show (Weighted.bare m).z=m.z by rfl] at hl hr
  rw [fixed,row_decomp,if_neg (by omega),he,one_mul,show 2*i+2-1=2*i+1 by omega]
  unfold plain
  linarith only [hl,hr]

end Fibre

end Patterns.Weighted.AxisFlow
