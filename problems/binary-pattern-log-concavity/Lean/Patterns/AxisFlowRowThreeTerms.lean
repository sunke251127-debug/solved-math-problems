import Patterns.AxisFlowRowDiagonal

/-!
# The middle row at width three

Retain all-double placements and all placements with a
single ordinary tile. The latter can have any of the three
permitted lengths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem double_term (m : Model Z) (s n i a : ℕ) :
    m.z^i*shifted n s (a+3*i) ≤ row m 3 s n (2*i) a := by
  induction i generalizing a with
  | zero => simp [row]
  | succ i ih =>
    rw [Nat.mul_succ 2,advance,pow_succ,show a+3*(i+1)=a+3+3*i by omega,
      mul_comm (m.z^i) m.z,mul_assoc m.z]
    exact (mul_le_mul_of_nonneg_left (ih (a+3)) m.hz).trans
      (le_add_of_nonneg_left (add_nonneg (add_nonneg (Fibre.row_nn _ _ _ _ _ _)
        (Fibre.row_nn _ _ _ _ _ _)) (Fibre.row_nn _ _ _ _ _ _)))

theorem odd_terms (m : Model Z) (s n i a : ℕ) :
    m.z^i*((i:ℝ)+1)*(shifted n s (a+3*i+1)+shifted n s (a+3*i+2)+shifted n s (a+3*i+3)) ≤
      row m 3 s n (2*i+1) a := by
  induction i generalizing a with
  | zero =>
    rw [show 2*0+1=1 by decide,first]
    simp only [pow_zero,Nat.cast_zero,zero_add,one_mul,mul_zero,Nat.add_zero]
    exact le_add_of_nonneg_right (mul_nonneg m.hb (Fibre.shift_nn n s a))
  | succ i ih =>
    have h₁ := double_term m s n (i+1) (a+1)
    have h₂ := double_term m s n (i+1) (a+2)
    have h₃ := double_term m s n (i+1) (a+3)
    rw [show a+1+3*(i+1)=a+3*(i+1)+1 by omega] at h₁
    rw [show a+2+3*(i+1)=a+3*(i+1)+2 by omega] at h₂
    rw [show a+3+3*(i+1)=a+3*(i+1)+3 by omega] at h₃
    rw [show 2*(i+1)+1=2*i+1+2 by omega,advance,
      show 2*i+1+1=2*(i+1) by omega,Nat.cast_succ]
    have h₄ := mul_le_mul_of_nonneg_left (ih (a+3)) m.hz
    rw [show a+3+3*i=a+3*(i+1) by omega] at h₄
    rw [pow_succ] at h₁ h₂ h₃ ⊢
    linarith only [h₁,h₂,h₃,h₄]

theorem marked_terms (m : Model Z) (he : m.boundary=1) (s n i : ℕ) :
    m.z^i*(((i:ℝ)+1)*(shifted n s (3*i+1)+shifted n s (3*i+2)+shifted n s (3*i+3))+
      m.z*shifted n s (3*i+3)) ≤ value m n (2*i+2) s := by
  have hl := double_term (Weighted.bare m) s n (i+1) 0
  have hr := odd_terms (Weighted.bare m) s n i 0
  simp only [zero_add,show (Weighted.bare m).z=m.z by rfl] at hl hr
  rw [Nat.mul_succ 2,Nat.mul_succ 3,pow_succ] at hl
  rw [unpack m _ _ (by omega),he,one_mul,show 2*i+2-1=2*i+1 by omega]
  unfold plain
  linarith only [hl,hr]

end RowNewton

end Patterns.Weighted.AxisFlow
