import Patterns.AxisFlowRowWideEven

/-!
# Endpoint terms in the fixed-degree comparison

A zero boundary gives the even comparison without loss.
With a unit boundary and activity at least one, cancel
the last term before estimating the remaining sum.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideRow

theorem loss_odd (m : Model Z) (hh : Fibre.SmoothPath p m.z) (hi : 2*i ≤ s+1) (n : ℕ) :
    -m.z*(m.z^i)^2*(shifted n s (p*i)*shifted n s (p*i+p)) ≤
      Fibre.defect m p s n (2*i) 0 := by
  have h := Fibre.defect_even m p s n hh i 0 hi
  simp only [zero_add,Fibre.endpoint,show ∀ a, row m p s n 0 a=shifted n s a from fun _ => rfl] at h
  rw [show m.z^(2*i)=(m.z^i)^2 by rw [Nat.mul_comm 2 i,pow_mul]] at h
  linarith only [h,mul_nonneg (mul_nonneg (sq_nonneg (m.z^i)) (Fibre.shift_nn n s (p*i)))
    (mul_nonneg m.hb (Fibre.row_nn m p s n 1 (p*i)))]

theorem loss_free (m : Model Z) (hh : Fibre.SmoothPath p m.z) (he : m.boundary=0)
    (hi : 2*i+1 ≤ s+1) (n : ℕ) : 0 ≤ Fibre.defect m p s n (2*i+1) 0 := by
  apply le_trans _ (Fibre.defect_odd m p s n hh i 0 hi)
  rw [zero_add,Fibre.endpoint,he,zero_mul,zero_sub,neg_mul,neg_mul_neg]
  exact mul_nonneg (mul_nonneg (pow_nonneg m.hz _) (Fibre.row_nn _ _ _ _ _ _))
    (mul_nonneg m.hz (Fibre.row_nn _ _ _ _ _ _))

theorem loss_even (m : Model Z) (hh : Fibre.SmoothPath p m.z) (hp : 1 ≤ p)
    (hz : 1 ≤ m.z) (he : m.boundary=1) (hi : 2*i+1 ≤ s+1) (n : ℕ) :
    -m.z*(m.z^i)^2*(shifted n s (p*i+p)*(shifted n s (p*i)+inside p n s (p*i))) ≤
      Fibre.defect m p s n (2*i+1) 0 := by
  have h := Fibre.defect_odd m p s n hh i 0 hi
  simp only [zero_add,Fibre.endpoint,row,parts_sum hp,he,one_mul] at h
  rw [pow_succ,show m.z^(2*i)=(m.z^i)^2 by rw [Nat.mul_comm 2 i,pow_mul]] at h
  linarith only [h,mul_le_mul_of_nonneg_right hz
    (show 0 ≤ m.z*(m.z^i)^2*shifted n s (p*i+p)^2 from
      mul_nonneg (mul_nonneg m.hz (sq_nonneg _)) (sq_nonneg _))]

end WideRow

end Patterns.Weighted.AxisFlow
