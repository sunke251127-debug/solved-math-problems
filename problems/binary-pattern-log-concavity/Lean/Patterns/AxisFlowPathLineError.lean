import Patterns.AxisFlowPathLinePrices

/-!
# The fixed-degree estimate outside one boundary case

An even row with no boundary has no endpoint loss. The only exceptional size left by the estimates is four with a boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer PathSpectrum RowNewton WideRow

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve
variable {e : Bool} {c : Center}

namespace PathLine

theorem fixed (hh : Fibre.SmoothPath p m.z) (hp : 4 ≤ p)
    (hm : r=4 → e=false) (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ)) (hk : 4 ≤ k)
    (hr : k ≤ r) (hl : r ≤ s+1) :
    -m.z*entryAt m p n r s^2 ≤
      10*((k:ℝ)+1)*(entryAt m p n r s^2-entryAt m p n (r-1) s*entryAt m p n (r+1) s) := by
  by_cases ho : r%2=1
  · obtain ⟨i,rfl⟩ : ∃ i, r=2*i+1 := ⟨r/2,by omega⟩
    have hu := loss_odd m hh (by omega : 2*i ≤ s+1) n
    have hb := odd_cost m hh hp (by omega : 2 ≤ i) s n
    have h : (k:ℝ) ≤ 2*i+1 := by exact_mod_cast hr
    rw [Nat.add_sub_cancel]
    exact Fibre.pay_defect m.hz (by positivity)
      (by linarith only [h] : 10*((k:ℝ)+1) ≤
          10*((2*(i:ℝ)+1)+1))
      (mul_nonneg (Fibre.shift_nn _ _ _) (Fibre.shift_nn _ _ _)) hu (sq_nonneg _) hb
  obtain ⟨i,rfl⟩ : ∃ i, r=2*i+2 := ⟨r/2-1,by omega⟩
  rw [show 2*i+2-1=2*i+1 by omega]
  cases e
  · have h₁ := loss_free m hh (by simpa using he) (by omega : 2*i+1 ≤ s+1) n
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.hz) (sq_nonneg _))
      (mul_nonneg (by positivity) h₁)
  · have he' : m.boundary=1 := by simpa using he
    have hu := loss_even m hh (by omega) hz he' (by omega : 2*i+1 ≤ s+1) n
    have hb := even_cost hh hp he' (by by_contra ht; have := hm (by omega); contradiction : 2 ≤ i) s n
    have h : (k:ℝ) ≤ 2*i+2 := by exact_mod_cast hr
    exact Fibre.pay_defect m.hz (by positivity)
      (by linarith only [h] : 10*((k:ℝ)+1) ≤ 10*(2*(i:ℝ)+3))
      (mul_nonneg (Fibre.shift_nn _ _ _) (add_nonneg (Fibre.shift_nn _ _ _) (inside_nn _ _ _ _)))
      hu (sq_nonneg _) hb

end PathLine

end Patterns.Weighted.AxisFlow
