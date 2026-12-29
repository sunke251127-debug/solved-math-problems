import Patterns.AxisFlowRowSmallFactor
import Patterns.AxisFlowRowFree

/-!
# The single tile at width four

Use parameter two for a single ordinary tile.
Its coefficients are four from length five on.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem four_flat (n : ℕ) : Avoid.step 4 (5+n)=4 := by
  rw [show 5+n=(4+n)+1 by omega,step_value,min_eq_right (by omega)]
  norm_num

theorem four_sum (n : ℕ) : (unitPart ⊛ Avoid.step 4) (5+n)=6+4*(n:ℝ) := by
  induction n with
  | zero =>
    norm_num [← prefix_formula,sum_range_succ,step_value,(step_kernel _).zero]
  | succ n ih =>
    rw [← Nat.add_assoc,unit_step,ih,four_flat,Nat.cast_succ]
    ring

theorem four_condition : Condition 2 (Avoid.step 4) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with h|h
  · subst j
    linarith only [swap_test 2 (Avoid.step 4) i i]
  rw [test_form _ (step_kernel 4).zero]
  rcases le_or_gt 6 j with hj|hj
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show 6+l=5+(1+l) by omega,four_flat,four_sum,
      show 5+(1+l)-1=5+l by omega,four_flat]
    rcases le_or_gt 6 i with hi|hi
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [show 6+a=5+(1+a) by omega,four_flat,four_sum,
        show 5+(1+a)-1=5+a by omega,four_flat]
      push_cast
      have ha : (a:ℝ) ≤ l := by exact_mod_cast (show a ≤ l by omega)
      linarith only [ha]
    · interval_cases i <;>
        norm_num [← prefix_formula,sum_range_succ,step_value,(step_kernel _).zero] <;>
        linarith only [Nat.cast_nonneg (α:=ℝ) l]
  · interval_cases j <;> interval_cases i <;>
      norm_num [← prefix_formula,sum_range_succ,step_value,(step_kernel _).zero]

end RowNewton

end Patterns.Weighted.AxisFlow
