import Patterns.AxisFlowTrioFee

/-!
# An error estimate for width three

Use the same fee in both parities. An even row without
a boundary term has no horizontal loss.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv RowNewton

variable {p k r s i j n a b t u d K P : ℕ} {e : Bool} {Z z x y w A B C M L D : ℝ}
  {m : Model Z} {c : Center}

namespace Trio

theorem error (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ))
    (hk : 4 ≤ k) (hr : k ≤ r) (hl : r ≤ s+1) :
    -m.z*value m n r s^2 ≤
      fee k*(value m n r s^2-value m n (r-1) s*value m n (r+1) s) := by
  by_cases ho : r%2=1
  · obtain ⟨i,rfl⟩ : ∃ i, r=2*i+1 := ⟨r/2,by omega⟩
    have hu := loss_odd m (by omega : 2*i ≤ s+1) n
    rw [Nat.add_sub_cancel]
    exact Fibre.pay_defect m.hz (fee_nn k) (fee_odd hk hr)
      (mul_nonneg (Fibre.shift_nn _ _ _) (Fibre.shift_nn _ _ _)) hu (sq_nonneg _)
      (odd_square m n s i)
  obtain ⟨i,rfl⟩ : ∃ i, r=2*i+2 := ⟨r/2-1,by omega⟩
  rw [show 2*i+2-1=2*i+1 by omega]
  cases e
  · have h := RowNewton.plain_even m (by simpa using he) (by omega : 2*i+1 ≤ s+1) n
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.hz) (sq_nonneg _))
      (mul_nonneg (fee_nn k) h)
  have he' : m.boundary=1 := by simpa using he
  have hu := loss_even m hz he' (by omega : 2*i+1 ≤ s+1) n
  exact Fibre.pay_defect m.hz (fee_nn k) (fee_even hk hr)
    (mul_nonneg (Fibre.shift_nn _ _ _)
      (add_nonneg (add_nonneg (Fibre.shift_nn _ _ _) (Fibre.shift_nn _ _ _)) (Fibre.shift_nn _ _ _)))
    hu (sq_nonneg _) (even_square he' n s i)

end Trio

end Patterns.Weighted.AxisFlow
