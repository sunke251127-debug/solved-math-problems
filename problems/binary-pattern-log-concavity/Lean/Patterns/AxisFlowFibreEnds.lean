import Patterns.AxisFlowFibreParity

/-!
# Width-two bounds on the two Cassini errors

At an odd middle index discard the nonnegative contribution
of the first edge. At an even one this edge is the only
possible source of loss. From weight one, the final binomial
term cancels out of the estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem shift_nn (n s a : ℕ) : 0 ≤ shifted n s a := by
  unfold shifted
  split <;> positivity

theorem row_zero (m : Model Z) (s n a : ℕ) : row m 2 s n 0 a = shifted n s a := rfl

theorem row_one (m : Model Z) (s n a : ℕ) :
    row m 2 s n 1 a =
      shifted n s (a+1)+shifted n s (a+2)+m.boundary*shifted n s a := by
  simp [row,sum_range_succ]

theorem loss_odd (m : Model Z) (hi : 2*i ≤ s+1) (n : ℕ) :
    -m.z*(m.z^i)^2*(shifted n s (2*i)*shifted n s (2*i+2)) ≤
      defect m 2 s n (2*i) 0 := by
  have h := defect_even m 2 s n (Fibre.short_path (.inl rfl) m.hz) i 0 hi
  simp only [zero_add,endpoint,row_zero] at h
  rw [show m.z^(2*i)=(m.z^i)^2 by rw [Nat.mul_comm 2 i,pow_mul]] at h
  linarith only [h,mul_nonneg (mul_nonneg (sq_nonneg (m.z^i)) (shift_nn n s (2*i)))
    (mul_nonneg m.hb (row_nn m 2 s n 1 (2*i)))]

theorem plain_even (m : Model Z) (he : m.boundary=0) (hi : 2*i+1 ≤ s+1) (n : ℕ) :
    0 ≤ defect m 2 s n (2*i+1) 0 := by
  apply le_trans _ (defect_odd m 2 s n (Fibre.short_path (.inl rfl) m.hz) i 0 hi)
  rw [zero_add,endpoint,he,zero_mul,zero_sub,neg_mul,neg_mul_neg]
  exact mul_nonneg (mul_nonneg (pow_nonneg m.hz _) (row_nn _ _ _ _ _ _))
    (mul_nonneg m.hz (row_nn _ _ _ _ _ _))

theorem loss_even (m : Model Z) (hz : 1 ≤ m.z) (he : m.boundary=1)
    (hi : 2*i+1 ≤ s+1) (n : ℕ) :
    -m.z*(m.z^i)^2*(shifted n s (2*i+2)*(shifted n s (2*i)+shifted n s (2*i+1))) ≤
      defect m 2 s n (2*i+1) 0 := by
  have h := defect_odd m 2 s n (Fibre.short_path (.inl rfl) m.hz) i 0 hi
  simp only [zero_add,endpoint,row_one,he,one_mul,row_zero] at h
  rw [pow_succ,show m.z^(2*i)=(m.z^i)^2 by rw [Nat.mul_comm 2 i,pow_mul]] at h
  linarith only [h,mul_le_mul_of_nonneg_right hz
    (show 0 ≤ m.z*(m.z^i)^2*shifted n s (2*i+2)^2 from
      mul_nonneg (mul_nonneg m.hz (sq_nonneg _)) (sq_nonneg _))]

end Fibre

end Patterns.Weighted.AxisFlow
