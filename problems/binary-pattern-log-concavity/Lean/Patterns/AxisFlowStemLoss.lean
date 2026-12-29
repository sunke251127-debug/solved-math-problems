import Patterns.AxisFlowStemBoundary

/-!
# Horizontal products at the smallest width

In both parities the only possible loss is an endpoint
product. With a nonzero boundary and an odd row one unit
of weight can be subtracted from the loss factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial Finset

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

theorem odd_loss (m : Model Z) (hi : 2*i ≤ s+1) (n : ℕ) :
    -m.z*(m.z^i)^2*(shifted n s i*shifted n s (i+1)) ≤
      fixed m n (2*i+1) s^2-fixed m n (2*i) s*fixed m n (2*i+2) s := by
  have h := WideRow.loss_odd m (smooth m.hz) hi n
  rw [one_mul] at h
  exact h

theorem marked_loss (he : m.boundary=1) (hi : 2*i ≤ s+1) (n : ℕ) :
    -(m.z-1)*(m.z^i)^2*(shifted n s i*shifted n s (i+1)) ≤
      fixed m n (2*i+1) s^2-fixed m n (2*i) s*fixed m n (2*i+2) s := by
  have h := Fibre.defect_even m 1 s n (smooth m.hz) i 0 hi
  simp only [zero_add,one_mul,Fibre.endpoint,row,sum_range_succ,sum_range_zero,
    add_zero,he] at h
  rw [show m.z^(2*i)=(m.z^i)^2 by rw [Nat.mul_comm 2 i,pow_mul]] at h
  apply le_trans _ h
  linarith only [sq_nonneg (m.z^i*shifted n s i)]

theorem even_loss (hz : 1 ≤ m.z) (he : m.boundary=1) (hi : 2*i+1 ≤ s+1) (n : ℕ) :
    -m.z*(m.z^i)^2*(shifted n s i*shifted n s (i+1)) ≤
      fixed m n (2*i+2) s^2-fixed m n (2*i+1) s*fixed m n (2*i+3) s := by
  have h := WideRow.loss_even m (smooth m.hz) le_rfl hz he hi n
  simp only [one_mul,WideRow.inside,Nat.sub_self,sum_range_zero,add_zero] at h
  rw [mul_comm (shifted n s i)]
  exact h

theorem free_loss (he : m.boundary=0) (hi : 2*i+1 ≤ s+1) (n : ℕ) :
    0 ≤ fixed m n (2*i+2) s^2-fixed m n (2*i+1) s*fixed m n (2*i+3) s :=
  WideRow.loss_free m (smooth m.hz) he hi n

end Stem

end Patterns.Weighted.AxisFlow
