import Patterns.AxisFlowTipCover

/-!
# Combining the odd and even errors

In an even row without a boundary the defect is already
nonnegative. In the two other cases the square of the middle
coefficient absorbs the endpoint contribution.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer RowNewton WideRow

variable {p k s n a b i j q w u v t d r l e h M N P K : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}
variable {Z : ℝ} {m : Model Z} {bnd : Bool}

namespace Third

theorem price_error (hh : Fibre.SmoothPath p m.z) (hp : p=4 ∨ p=5)
    (hz : 1 ≤ m.z) (he : m.boundary=(bnd.toNat:ℝ)) (hk : 4 ≤ k)
    (hr : k ≤ r) (hl : r ≤ s+1) :
    -m.z*entryAt m p n r s^2 ≤
      price k (costAt p k bnd)*(entryAt m p n r s^2-entryAt m p n (r-1) s*entryAt m p n (r+1) s) := by
  have ha := price_nn (show costAt p k bnd ≤ 2*k+1 by unfold costAt; omega)
  by_cases ho : r%2=1
  · obtain ⟨i,rfl⟩ : ∃ i, r=2*i+1 := ⟨r/2,by omega⟩
    have hu := WideRow.loss_odd m hh (by omega : 2*i ≤ s+1) n
    have hb := odd_bound m hh hp hk hr s n bnd
    rw [Nat.add_sub_cancel]
    exact Fibre.pay_defect m.hz ha le_rfl
      (mul_nonneg (Fibre.shift_nn _ _ _) (Fibre.shift_nn _ _ _)) hu (sq_nonneg _) hb
  obtain ⟨i,rfl⟩ : ∃ i, r=2*i+2 := ⟨r/2-1,by omega⟩
  rw [show 2*i+2-1=2*i+1 by omega]
  cases bnd
  · have h₁ := WideRow.loss_free m hh (by simpa using he) (by omega : 2*i+1 ≤ s+1) n
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.hz) (sq_nonneg _))
      (mul_nonneg ha h₁)
  · have he' : m.boundary=1 := by simpa using he
    have hu := WideRow.loss_even m hh (by omega) hz he' (by omega : 2*i+1 ≤ s+1) n
    have hb := even_bound hh hp hk hr he' s n
    exact Fibre.pay_defect m.hz ha le_rfl
      (mul_nonneg (Fibre.shift_nn _ _ _) (add_nonneg (Fibre.shift_nn _ _ _) (inside_nn _ _ _ _)))
      hu (sq_nonneg _) hb

end Third

end Patterns.Weighted.AxisFlow
