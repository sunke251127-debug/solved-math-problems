import Patterns.AxisFlowFibreTwoTerms

/-!
# The extra shortest placement in the fourth row

At three ordinary slots there is also an all-single term
of delay three. The marked fourth row inherits it.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem third_terms (m : Model Z) (s n : ℕ) :
    m.z*2*(shifted n s 3+shifted n s 4)+shifted n s 3 ≤ row m 2 s n 3 0 := by
  have h₁ := even_terms m s n 0 1
  have h₂ := even_terms m s n 0 2
  norm_num at h₁ h₂
  rw [show 3=1+2 by rfl,row_step,row_one]
  linarith only [h₁,h₂,shift_nn n s 4,
    mul_nonneg m.hz (mul_nonneg m.hb (shift_nn n s 2))]

theorem marked_fourth (m : Model Z) (he : m.boundary=1) (s n : ℕ) :
    m.z*(2*shifted n s 3+(5+m.z)*shifted n s 4)+shifted n s 3 ≤ fixed m n 4 s := by
  have hl := even_terms (Weighted.bare m) s n 1 0
  have hr := third_terms (Weighted.bare m) s n
  norm_num [show (Weighted.bare m).z=m.z by rfl] at hl hr
  rw [fixed,row_decomp,if_neg (by decide),he,one_mul]
  unfold plain
  linarith only [hl,hr]

end Fibre

end Patterns.Weighted.AxisFlow
