import Patterns.AxisFlowRowPair

/-!
# The two-tile inequality without a weight cap

For lengths from eight on the shifted row also has its
affine expression. Separate just the four shorter positive
indices before translating both lengths to nonnegative variables.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

private lemma table_three (z : ℝ) :
    pair 3 z 0=0 ∧ pair 3 z 1=0 ∧ pair 3 z 2=0 ∧ pair 3 z 3=0 ∧
    pair 3 z 4=1 ∧ pair 3 z 5=4+z ∧ pair 3 z 6=10+2*z ∧ pair 3 z 7=18+3*z := by
  refine ⟨pair_start z,?_,?_,?_,?_,?_,?_,pair_seven z⟩ <;>
    norm_num [pair,domino_at,convolve,sum_range_succ,step_value,(step_kernel _).zero]
  ring

theorem pair_long (hz : 0 ≤ z) (hi : 8 ≤ i) (hij : i < j) :
    0 ≤ test 2 (pair 3 z) i j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 8+a+1 ≤ j from hij)
  rw [test_form _ (pair_start z),show 8+a=7+(1+a) by omega,
    show 7+(1+a)+1+b=7+(2+a+b) by omega,
    show 7+(1+a)-1=7+a by omega,show 7+(2+a+b)-1=7+(1+a+b) by omega]
  simp only [pair_sum,pair_tail]
  push_cast
  ring_nf
  positivity

set_option maxHeartbeats 600000 in
theorem pair_mixed (hz : 0 ≤ z) (hl : 4 ≤ i) (hi : i < 8) (hj : 8 ≤ j) :
    0 ≤ test 2 (pair 3 z) i j := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [test_form _ (pair_start z),show 8+b=7+(1+b) by omega,
    pair_tail,pair_sum,show 7+(1+b)-1=7+b by omega,pair_tail]
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := table_three z
  interval_cases i <;>
    norm_num [← prefix_formula,sum_range_succ,h0,h1,h2,h3,h4,h5,h6,h7] <;>
    rw [← sub_nonneg] <;> ring_nf <;> positivity

set_option maxHeartbeats 800000 in
theorem pair_short (hz : 0 ≤ z) (hl : 4 ≤ i) (hij : i < j) (hj : j < 8) :
    0 ≤ test 2 (pair 3 z) i j := by
  rw [test_form _ (pair_start z)]
  have h : 5 ≤ j := by omega
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := table_three z
  interval_cases j <;> interval_cases i <;>
    norm_num [← prefix_formula,sum_range_succ,h0,h1,h2,h3,h4,h5,h6,h7] <;>
    rw [← sub_nonneg] <;> ring_nf <;> positivity

theorem pair_condition (hz : 0 ≤ z) : Condition 2 (pair 3 z) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with h|h
  · subst j
    linarith only [swap_test 2 (pair 3 z) i i]
  rcases le_or_gt 4 i with hl|hl
  · rcases le_or_gt 8 i with hi|hi
    · exact pair_long hz hi h
    rcases le_or_gt 8 j with hj|hj
    · exact pair_mixed hz hl hi hj
    exact pair_short hz hl h hj
  apply test_small (short_kernel (Or.inr rfl) hz) <;> interval_cases i <;>
    norm_num [← prefix_formula,pair,domino_at,convolve,sum_range_succ,step_value,
      (step_kernel _).zero]

end RowNewton

end Patterns.Weighted.AxisFlow
