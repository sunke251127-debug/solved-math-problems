import Patterns.AxisFlowFibreEnds

/-!
# Retaining one ordinary tile

At width two a double tile and two shortest single tiles have
the same delay. In an odd row retain all placements of the
one ordinary tile, at either of its two lengths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem row_step (m : Model Z) (s n r a : ℕ) :
    row m 2 s n (r+2) a =
      row m 2 s n (r+1) (a+1)+row m 2 s n (r+1) (a+2)+m.z*row m 2 s n r (a+2) := by
  rw [row]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]

theorem double_term (m : Model Z) (s n i a : ℕ) :
    m.z^i*shifted n s (a+2*i) ≤ row m 2 s n (2*i) a := by
  induction i generalizing a with
  | zero => simp [row]
  | succ i ih =>
    rw [Nat.mul_succ,row_step,pow_succ,show a+(2*i+2)=a+2+2*i by omega,
      mul_comm (m.z^i) m.z,mul_assoc m.z]
    exact (mul_le_mul_of_nonneg_left (ih (a+2)) m.hz).trans
      (le_add_of_nonneg_left (add_nonneg (row_nn _ _ _ _ _ _) (row_nn _ _ _ _ _ _)))

theorem odd_terms (m : Model Z) (s n i a : ℕ) :
    m.z^i*((i:ℝ)+1)*(shifted n s (a+2*i+1)+shifted n s (a+2*i+2)) ≤
      row m 2 s n (2*i+1) a := by
  induction i generalizing a with
  | zero =>
    rw [show 2*0+1=1 by decide,row_one]
    simp only [pow_zero,Nat.cast_zero,zero_add,one_mul,mul_zero,Nat.add_zero]
    exact le_add_of_nonneg_right (mul_nonneg m.hb (shift_nn n s a))
  | succ i ih =>
    have h₁ := double_term m s n (i+1) (a+1)
    have h₂ := double_term m s n (i+1) (a+2)
    rw [show a+1+2*(i+1)=a+2*(i+1)+1 by omega] at h₁
    rw [show a+2+2*(i+1)=a+2*(i+1)+2 by omega] at h₂
    rw [show 2*(i+1)+1=2*i+1+2 by omega,row_step,
      show 2*i+1+1=2*(i+1) by omega,Nat.cast_succ]
    have h₃ := mul_le_mul_of_nonneg_left (ih (a+2)) m.hz
    rw [show a+2+2*i=a+2*(i+1) by omega] at h₃
    rw [pow_succ] at h₁ h₂ ⊢
    linarith only [h₁,h₂,h₃]

end Fibre

end Patterns.Weighted.AxisFlow
