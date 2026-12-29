import Patterns.AxisFlowRowSums
import Patterns.DimerTile

/-!
# Free and bounded single tiles

The coefficient of the ordinary tile at width three
is constant from length four on. A shift past that
point has an affine prefix sum.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem test_small (hf : Kernel F) (hs : F i=0) (hl : F (i-1)=0)
    (hu : (unitPart ⊛ F) i=0) (s j : ℕ) : 0 ≤ test s F i j := by
  simp [test_form _ hf.zero,hs,hl,hu]

theorem free_condition : Condition 1 unitPart := by
  intro i j hij
  rcases eq_or_lt_of_le hij with h|h
  · subst j
    linarith only [swap_test 1 unitPart i i]
  rw [test_form _ unit_kernel.zero,free_pair,free_pair]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from h)
  cases i with
  | zero =>
    simp [unitPart]
  | succ i =>
    cases i <;> simp [unitPart] <;> linarith [Nat.cast_nonneg (α:=ℝ) l]

theorem step_flat (n : ℕ) : Avoid.step 3 (4+n)=3 := by
  rw [show 4+n=(3+n)+1 by omega,step_value,min_eq_right (by omega)]
  norm_num

theorem step_sum (n : ℕ) : (unitPart ⊛ Avoid.step 3) (4+n)=3+3*(n:ℝ) := by
  induction n with
  | zero =>
    norm_num [← prefix_formula,sum_range_succ,step_value,(step_kernel _).zero]
  | succ n ih =>
    rw [← Nat.add_assoc,unit_step,ih,step_flat,Nat.cast_succ]
    ring

theorem ordinary_condition : Condition 1 (Avoid.step 3) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with h|h
  · subst j
    linarith only [swap_test 1 (Avoid.step 3) i i]
  rw [test_form _ (step_kernel 3).zero]
  rcases le_or_gt 5 j with hj|hj
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show 5+l=4+(1+l) by omega,step_flat,step_sum,
      show 4+(1+l)-1=4+l by omega,step_flat]
    rcases le_or_gt 5 i with hi|hi
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [show 5+a=4+(1+a) by omega,step_flat,step_sum,
        show 4+(1+a)-1=4+a by omega,step_flat]
      push_cast
      linarith
    · interval_cases i <;>
        norm_num [← prefix_formula,sum_range_succ,step_value,(step_kernel _).zero] <;>
        linarith only [Nat.cast_nonneg (α:=ℝ) l]
  · interval_cases j <;> interval_cases i <;>
      norm_num [← prefix_formula,sum_range_succ,step_value,(step_kernel _).zero]

end RowNewton

end Patterns.Weighted.AxisFlow
