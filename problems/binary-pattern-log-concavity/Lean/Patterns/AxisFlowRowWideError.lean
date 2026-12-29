import Patterns.AxisFlowRowWideLoss
import Patterns.AxisFlowFibreOddBound

/-!
# A uniform relative error at fixed degree

For every width from four on, smooth unmarked paths
suffice. The coefficient may be as large as eight fifths
of the width, including six at width four and eight at width five.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideRow

theorem scaled_error {e : Bool} (hh : Fibre.SmoothPath p m.z) (hp : 4 ≤ p)
    (hA : 0 ≤ A) (ha : 5*A ≤ 8*(p:ℝ)) (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ)) (hk : 4 ≤ k)
    (hr : k ≤ r) (hl : r ≤ s+1) :
    -m.z*entryAt m p n r s^2 ≤
      A*((k:ℝ)+1)*(entryAt m p n r s^2-entryAt m p n (r-1) s*entryAt m p n (r+1) s) := by
  by_cases ho : r%2=1
  · obtain ⟨i,rfl⟩ : ∃ i, r=2*i+1 := ⟨r/2,by omega⟩
    have hu := loss_odd m hh (by omega : 2*i ≤ s+1) n
    have hb := scaled_odd m hh hp hA ha (by omega : 1 ≤ i) s n
    have h : (k:ℝ) ≤ 2*i+1 := by exact_mod_cast hr
    rw [Nat.add_sub_cancel]
    exact Fibre.pay_defect m.hz (by positivity)
      (by linarith only [mul_le_mul_of_nonneg_left h hA] : A*((k:ℝ)+1) ≤
          A*((2*(i:ℝ)+1)+1))
      (mul_nonneg (Fibre.shift_nn _ _ _) (Fibre.shift_nn _ _ _)) hu (sq_nonneg _) hb
  obtain ⟨i,rfl⟩ : ∃ i, r=2*i+2 := ⟨r/2-1,by omega⟩
  rw [show 2*i+2-1=2*i+1 by omega]
  cases e
  · have h₁ := loss_free m hh (by simpa using he) (by omega : 2*i+1 ≤ s+1) n
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.hz) (sq_nonneg _))
      (mul_nonneg (by positivity) h₁)
  · have he' : m.boundary=1 := by simpa using he
    have hu := loss_even m hh (by omega) hz he' (by omega : 2*i+1 ≤ s+1) n
    have hb := scaled_even hh hp ha he' (by omega : 1 ≤ i) s n
    have h : (k:ℝ) ≤ 2*i+2 := by exact_mod_cast hr
    exact Fibre.pay_defect m.hz (by positivity)
      (by linarith only [mul_le_mul_of_nonneg_left h hA] : A*((k:ℝ)+1) ≤ A*(2*(i:ℝ)+3))
      (mul_nonneg (Fibre.shift_nn _ _ _) (add_nonneg (Fibre.shift_nn _ _ _) (inside_nn _ _ _ _)))
      hu (sq_nonneg _) hb

theorem fixed_error {e : Bool} (hh : Fibre.SmoothPath p m.z) (hp : 4 ≤ p)
    (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ)) (hk : 4 ≤ k)
    (hr : k ≤ r) (hl : r ≤ s+1) :
    -m.z*entryAt m p n r s^2 ≤
      6*((k:ℝ)+1)*(entryAt m p n r s^2-entryAt m p n (r-1) s*entryAt m p n (r+1) s) :=
  scaled_error hh hp (by norm_num) (at_width hp) hz he hk hr hl

end WideRow

end Patterns.Weighted.AxisFlow
