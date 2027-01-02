import Patterns.AxisFlowRowThreeEnds

/-!
# The even remainder at width three

The final binomial term cancels when the edge is present.
When the edge is absent the determinant is nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem plain_even (m : Model Z) (he : m.boundary=0) (hi : 2*i+1 ≤ s+1) (n : ℕ) :
    0 ≤ Fibre.defect m 3 s n (2*i+1) 0 := by
  apply le_trans _ (Fibre.defect_odd m 3 s n (Fibre.short_path (.inr rfl) m.hz) i 0 hi)
  rw [zero_add,Fibre.endpoint,he,zero_mul,zero_sub,neg_mul,neg_mul_neg]
  exact mul_nonneg (mul_nonneg (pow_nonneg m.hz _) (Fibre.row_nn _ _ _ _ _ _))
    (mul_nonneg m.hz (Fibre.row_nn _ _ _ _ _ _))

theorem loss_even (m : Model Z) (hz : 1 ≤ m.z) (he : m.boundary=1)
    (hi : 2*i+1 ≤ s+1) (n : ℕ) :
    -m.z*(m.z^i)^2*(shifted n s (3*i+3)*
      (shifted n s (3*i)+shifted n s (3*i+1)+shifted n s (3*i+2))) ≤
      Fibre.defect m 3 s n (2*i+1) 0 := by
  have h := Fibre.defect_odd m 3 s n (Fibre.short_path (.inr rfl) m.hz) i 0 hi
  simp only [zero_add,Fibre.endpoint,first,he,one_mul,
    show ∀ a, row m 3 s n 0 a=shifted n s a from fun _ => rfl] at h
  rw [pow_succ,show m.z^(2*i)=(m.z^i)^2 by rw [Nat.mul_comm 2 i,pow_mul]] at h
  linarith only [h,mul_le_mul_of_nonneg_right hz
    (show 0 ≤ m.z*(m.z^i)^2*shifted n s (3*i+3)^2 from
      mul_nonneg (mul_nonneg m.hz (sq_nonneg _)) (sq_nonneg _))]

end RowNewton

end Patterns.Weighted.AxisFlow
