import Patterns.AxisFlowTailWeakOdd

/-!
# A cubic bound for the first-order coefficient

The lower continued fraction increases by at most
the coordinate at each step. In the upper fraction
it suffices to retain its value at zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Set

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_lower (hy : y ∈ Icc (0:ℝ) 1) (i : ℕ) :
    lower i y ≤ ((i:ℝ)+1)*y := by
  induction i with
  | zero => simp [lower]
  | succ i ih =>
    have hl := (lower_mem hy i).1
    rw [lower,Axis.step,Nat.cast_succ]
    apply le_trans (div_le_self (add_nonneg hy.1 hl) (le_add_of_nonneg_right hl))
    linarith only [ih]

theorem tail_profile (P : ℕ) (hj : 1 ≤ j) (hy : y ∈ Icc (0:ℝ) 1) :
    profile P j y ≤ (P:ℝ)-j+((j:ℝ)+2)^3*y := by
  have hh := upper_mono j (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hy hy.1
  rw [upper_zero] at hh
  have hl : (j:ℝ)+1 ≤ ((j:ℝ)+1)^2*upper j y := by
    have ht : ((j:ℝ)+1)^2*(1/((j:ℝ)+1)) = (j:ℝ)+1 := by field_simp
    linarith only [ht,mul_le_mul_of_nonneg_left hh (sq_nonneg ((j:ℝ)+1))]
  have hu : lower (j+1) y ≤ ((j:ℝ)+2)*y := by
    have hm := tail_lower hy (j+1)
    rw [Nat.cast_succ] at hm
    linarith only [hm]
  have hv : lower (j-1) y ≤ ((j:ℝ)+2)*y := by
    have hm := tail_lower hy (j-1)
    rw [Nat.cast_sub hj,Nat.cast_one] at hm
    linarith only [hm,hy.1]
  have ha : (j:ℝ)^2 ≤ ((j:ℝ)+2)^2 := by
    linarith only [Nat.cast_nonneg (α:=ℝ) j]
  unfold profile
  linarith only [hl,mul_le_mul_of_nonneg_left hu (sq_nonneg ((j:ℝ)+2)),
    mul_le_mul ha hv (lower_mem hy _).1 (sq_nonneg _)]

end Patterns.Weighted.AxisFlow
