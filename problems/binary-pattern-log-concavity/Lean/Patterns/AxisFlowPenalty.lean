import Patterns.AxisFlowTwoSlots

/-!
# Two upper bounds for the last boundary term

A direct comparison only costs the square of one ordinary
tile. For few slots it will be useful to keep the factor
coming from a double tile in the remaining row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ} {m : Model Z} {p : ℕ}

theorem first_smooth (m : Model Z) (p c : ℕ) : Smooth (tiles m p c 1) :=
  Or.inr ((free_smooth c).right (edge_kernel p m.hb))

theorem limited (hp : 2 ≤ p) (m : Model Z) (c n : ℕ) :
    penalty m p c n ≤ ordinary m p c 1 n^2 := by
  have ht := double_bound hp (first_smooth m p c) n
  apply le_trans _ ht
  rw [penalty,mul_comm m.boundary,mul_assoc,double_front]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (convolve_nn (step_kernel p).nn (double_nn p c) _)) (tiles_nn m p c _ _)

theorem capped_loss (hb : m.boundary=1) (c n : ℕ) :
    penalty m p c n ≤ (unitPart ⊛ tiles m p c 1) n * lastDouble p c n := by
  rw [penalty,hb,one_mul]
  exact peak (edge_before m p c) unit_kernel.nn n

theorem low_loss {c n : ℕ} (hp : 2 ≤ p) (hn : n < c+5) :
    penalty m p c n = 0 := by
  have hh : (unitPart ⊛ domino p ⊛ parts unitPart c) n = 0 := by
    rw [Length.swap,domino,delay_product _ _ _ (unit_kernel.product unit_kernel).zero,delay,
      Length.assoc,show unitPart ⊛ unitPart ⊛ unitPart ⊛ parts unitPart c =
        parts unitPart (c+3) by rfl]
    cases he : n-p with
    | zero => exact (free_leg _).2.zero
    | succ u => rw [unit_choose,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  rw [penalty,hh,mul_zero]

end Patterns.Weighted.AxisFlow
