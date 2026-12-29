import Patterns.AxisFlowRowThreeLoss
import Patterns.AxisFlowFibreGain

/-!
# From the three lengths to a strict score comparison

Both parities contribute at most the same relative
excess. The factorial estimate supplies the constant
term of the score gap.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem fixed_error {e : Bool} (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ))
    (hk : 4 ≤ k) (hr : k ≤ r) (hl : r ≤ s+1) :
    -m.z*value m n r s^2 ≤
      3*((k:ℝ)+1)*(value m n r s^2-value m n (r-1) s*value m n (r+1) s) := by
  by_cases ho : r%2=1
  · obtain ⟨i,rfl⟩ : ∃ i, r=2*i+1 := ⟨r/2,by omega⟩
    have hu := loss_odd m (by omega : 2*i ≤ s+1) n
    have hp := odd_bound m (by omega : 2 ≤ i) s n
    have h : (k:ℝ) ≤ 2*i+1 := by exact_mod_cast hr
    rw [Nat.add_sub_cancel]
    exact Fibre.pay_defect m.hz (by positivity)
      (by linarith : 3*((k:ℝ)+1) ≤ 3*((2*(i:ℝ)+1)+1))
      (mul_nonneg (Fibre.shift_nn _ _ _) (Fibre.shift_nn _ _ _)) hu (sq_nonneg _) hp
  · obtain ⟨i,rfl⟩ : ∃ i, r=2*i+2 := ⟨r/2-1,by omega⟩
    rw [show 2*i+2-1=2*i+1 by omega]
    cases e
    · have h₁ := plain_even m (by simpa using he) (by omega : 2*i+1 ≤ s+1) n
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.hz) (sq_nonneg _))
        (mul_nonneg (by positivity) h₁)
    · have he' : m.boundary=1 := by simpa using he
      have hu := loss_even m hz he' (by omega : 2*i+1 ≤ s+1) n
      have hp := even_bound hz he' (by omega : 1 ≤ i) s n
      have h : (k:ℝ) ≤ 2*i+2 := by exact_mod_cast hr
      exact Fibre.pay_defect m.hz (by positivity) (by linarith : 3*((k:ℝ)+1) ≤ 3*(2*(i:ℝ)+3))
        (mul_nonneg (Fibre.shift_nn _ _ _)
          (add_nonneg (add_nonneg (Fibre.shift_nn _ _ _) (Fibre.shift_nn _ _ _)) (Fibre.shift_nn _ _ _)))
        hu (sq_nonneg _) hp

theorem gain {e : Bool} (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ))
    (hk : 4 ≤ k) (hr : k ≤ r) (hl : r ≤ s+1) (hs : s ≤ k+1) (hn : r-1+s ≤ n)
    (hu : 0 < value m n r s) :
    (2-m.z)/3 < ((k:ℝ)+1)*(1-
      value m n (r-1) (s-1)*value m n (r+1) (s+1)/value m n r s^2) := by
  exact Fibre.score_gain hk hs m.hz hu (diagonal (by omega) (by omega) hl hn hu)
    (fixed_error hz he hk hr hl)

end RowNewton

end Patterns.Weighted.AxisFlow
