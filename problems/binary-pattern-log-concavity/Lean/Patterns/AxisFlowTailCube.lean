import Patterns.AxisFlowTailCap

/-!
# Bounding the cap at the first sixteen starting widths

Write the odd score as seventeen plus an offset
between zero and 106. Two multiplications by the
offset bound the cubic by a linear expression.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_cube (hj : j ≤ 123) (hw : P ≤ 16) (hl : P < j) :
    (j+2)^3 ≤ 18400*(j-P) := by
  rcases le_or_gt j 17 with hh|hh
  · exact (Nat.pow_le_pow_left (by omega : j+2 ≤ 19) 3).trans
      (le_trans (by norm_num : 19^3 ≤ (18400:ℕ)*1) (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (by omega : 17 ≤ j)
  have hu : i ≤ 106 := by omega
  have ha := Nat.mul_le_mul_right i hu
  have hb := Nat.mul_le_mul_right i ha
  apply le_trans _ (Nat.mul_le_mul_left 18400 (by omega : i+1 ≤ j-P))
  rw [hi]
  nlinarith only [ha,hb,Nat.zero_le i]

theorem smallCap.sixteen (hw : P ≤ 16) (hj : j ≤ 123) (hl : P < j) : smallCap P j := by
  refine ⟨hl,?_⟩
  have hh := Nat.mul_le_mul (tail_cube hj hw hl) (Nat.pow_le_pow_left hw 2)
  apply le_trans hh
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (by norm_num)

theorem sixteen_window (hp : 1 ≤ P) (hw : P ≤ 16) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hl : P < firstOddAtLeast K) (hJ : 1000000000000000000 ≤ J+1) :
    valid P K = LongPattern.window P K J := by
  have hj := firstOddAtLeast_le_of_odd hu (by decide)
  exact (smallCap.sixteen hw hj hl).window hp hk (by omega) hJ

end Patterns.Weighted.AxisFlow
