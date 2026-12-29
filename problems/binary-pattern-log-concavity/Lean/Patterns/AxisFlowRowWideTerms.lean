import Patterns.AxisFlowRowWideSquare

/-!
# One unpaired tile in an arbitrary width

In addition to all-domino tilings, retain every possible
placement and length of one ordinary tile. The shift
argument is kept explicit for use at a later offset.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideRow

def spanSum (p n s a : ℕ) := ∑ j ∈ range p, shifted n s (a+j+1)

theorem span_nn (p n s a : ℕ) : 0 ≤ spanSum p n s a :=
  sum_nonneg (fun _ _ => Fibre.shift_nn _ _ _)

theorem span_split (hp : 1 ≤ p) (n s a : ℕ) :
    spanSum p n s a=inside p n s a+shifted n s (a+p) :=
  parts_sum hp n s a

theorem doubles (m : Model Z) (p s n i a : ℕ) :
    m.z^i*shifted n s (a+p*i) ≤ row m p s n (2*i) a := by
  induction i generalizing a with
  | zero => simp [row]
  | succ i ih =>
    rw [Nat.mul_succ 2,row,pow_succ,Nat.mul_succ p,show a+(p*i+p)=a+p+p*i by omega,
      mul_comm (m.z^i) m.z,mul_assoc m.z]
    exact (mul_le_mul_of_nonneg_left (ih (a+p)) m.hz).trans
      (le_add_of_nonneg_left (sum_nonneg (fun _ _ => Fibre.row_nn _ _ _ _ _ _)))

theorem ordinary (m : Model Z) (p s n i a : ℕ) :
    m.z^i*((i:ℝ)+1)*spanSum p n s (a+p*i) ≤ row m p s n (2*i+1) a := by
  induction i generalizing a with
  | zero =>
    rw [show 2*0+1=1 by decide,row]
    simp only [pow_zero,Nat.cast_zero,zero_add,one_mul,mul_zero,Nat.add_zero]
    exact le_add_of_nonneg_right (mul_nonneg m.hb (Fibre.shift_nn n s a))
  | succ i ih =>
    have ha : m.z^(i+1)*spanSum p n s (a+p*(i+1)) ≤
        ∑ j ∈ range p, row m p s n (2*(i+1)) (a+j+1) := by
      rw [spanSum,mul_sum]
      apply sum_le_sum
      intro j _
      rw [show a+p*(i+1)+j+1=a+j+1+p*(i+1) by omega]
      exact doubles _ _ _ _ _ _
    have hb := mul_le_mul_of_nonneg_left (ih (a+p)) m.hz
    rw [show a+p+p*i=a+p*(i+1) by rw [Nat.mul_succ]; omega] at hb
    rw [show 2*(i+1)+1=2*i+1+2 by omega,row,
      show 2*i+1+1=2*(i+1) by omega,Nat.cast_succ]
    rw [pow_succ] at ha ⊢
    linarith only [ha,hb]

end WideRow

end Patterns.Weighted.AxisFlow
