import Patterns.DimerSlope

/-! Two one-slot factors and the free legs. The two literal boundaries
are distinguished because intermediate weights need not have the slope property. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

theorem slope_unit : Slope unitPart := by
  intro i j hij
  cases i with
  | zero => simp [moment,unit_kernel.zero,free_pair]
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [moment,Pi.add_apply,Pi.smul_apply,smul_eq_mul,free_pair,
        Nat.add_sub_cancel,Nat.cast_succ,unitPart,Nat.succ_ne_zero,if_false]
      linarith only [show (i:ℝ) ≤ j by exact_mod_cast (show i ≤ j by omega)]

theorem slope_capped (p : ℕ) : Slope (capped p) := by
  have h (i : ℕ) (hi : 1 ≤ i) (hv : i ≤ p) :
      ((1/2:ℝ) • capped p + unitPart ⊛ capped p) i=(i:ℝ)-1/2 := by
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Length.comm,← Avoid.step,
      show i=i-1+1 by omega,step_value,min_eq_left (by omega),
      Nat.cast_sub hi,Nat.cast_one]
    simp only [Nat.sub_add_cancel hi,capped,if_pos (And.intro hi hv)]
    ring
  intro i j hij
  have hn : 0 ≤ ((1/2:ℝ) • capped p + unitPart ⊛ capped p) j :=
    add_nonneg (mul_nonneg (by norm_num) ((capped_kernel p).nn _))
      (convolve_nn unit_kernel.nn (capped_kernel p).nn _)
  by_cases hj : 1 ≤ j ∧ j ≤ p
  · by_cases hi : 1 ≤ i
    · rw [h i hi (by omega),h j hj.1 hj.2,moment,moment,capped,capped,
        if_pos hj,if_pos (show 1 ≤ i ∧ i ≤ p by omega)]
      linarith only [show (i:ℝ) ≤ j by exact_mod_cast hij]
    · have he : i=0 := by omega
      subst i
      simp [moment,capped,convolve,unitPart]
  · rw [show moment (capped p) j=0 by simp [moment,capped,hj],zero_mul]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ((capped_kernel p).nn _)) hn

theorem slope_step (p : ℕ) : Slope (step p) :=
  (slope_capped p).product slope_unit (capped_kernel p) unit_kernel

theorem free_leg (q : ℕ) :
    Slope (parts unitPart (q+1)) ∧ Kernel (parts unitPart (q+1)) := by
  induction q with
  | zero => rw [parts_one]; exact ⟨slope_unit,unit_kernel⟩
  | succ q ih =>
    rw [parts]
    exact ⟨slope_unit.product ih.1 unit_kernel ih.2,unit_kernel.product ih.2⟩

end Patterns.Weighted.Dimer
