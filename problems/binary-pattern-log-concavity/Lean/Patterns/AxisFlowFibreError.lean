import Patterns.AxisFlowFibreEvenBound

/-!
# A uniform width-two bound at fixed degree

This bound has no remaining parity conditions. It applies
to both first-edge choices, and to every supported length
with at least one unit of excess.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem fixed_error {e : Bool} (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ))
    (hk : 4 ≤ k) (hr : k ≤ r) (hl : r ≤ s+1) (hs : s ≤ r+1) (hn : r+s+1 ≤ n) :
    -m.z*fixed m n r s^2 ≤
      3*((k:ℝ)+1)*(fixed m n r s^2-fixed m n (r-1) s*fixed m n (r+1) s) := by
  by_cases ho : r%2=1
  · obtain ⟨i,rfl⟩ : ∃ i, r=2*i+1 := ⟨r/2,by omega⟩
    have hu := loss_odd m (by omega : 2*i ≤ s+1) n
    have hp := odd_bound m (by omega : 2 ≤ i) hs hn
    have h : (k:ℝ) ≤ 2*i+1 := by exact_mod_cast hr
    rw [Nat.add_sub_cancel]
    exact pay_defect m.hz (by positivity)
      (by linarith : 3*((k:ℝ)+1) ≤ 3*((2*(i:ℝ)+1)+1))
      (mul_nonneg (shift_nn _ _ _) (shift_nn _ _ _)) hu (sq_nonneg _) hp
  · obtain ⟨i,rfl⟩ : ∃ i, r=2*i+2 := ⟨r/2-1,by omega⟩
    rw [show 2*i+2-1=2*i+1 by omega]
    cases e
    · have h₁ := plain_even m (by simpa using he) (by omega : 2*i+1 ≤ s+1) n
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.hz) (sq_nonneg _))
        (mul_nonneg (by positivity) h₁)
    · have he' : m.boundary=1 := by simpa using he
      have hu := loss_even m hz he' (by omega : 2*i+1 ≤ s+1) n
      have hp := even_bound hz he' (by omega : 1 ≤ i) hs hn
      have h : (k:ℝ) ≤ 2*i+2 := by exact_mod_cast hr
      exact pay_defect m.hz (by positivity) (by linarith : 3*((k:ℝ)+1) ≤ 3*(2*(i:ℝ)+3))
        (mul_nonneg (shift_nn _ _ _) (add_nonneg (shift_nn _ _ _) (shift_nn _ _ _)))
        hu (sq_nonneg _) hp

end Fibre

end Patterns.Weighted.AxisFlow
