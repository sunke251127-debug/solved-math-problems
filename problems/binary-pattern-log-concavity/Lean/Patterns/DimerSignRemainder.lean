import Patterns.DimerSignSigns
import Patterns.DimerSignLeading
import Patterns.DimerSignPolynomial

/-!
# Isolating the two top degrees

The sign argument for positive weights only needs one strictly
positive term below the odd top degree. For the even case the
top term alone gives strict positivity.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {p : Frame} {b : ℕ} {z : ℝ}

def Frame.remainder (p : Frame) (z : ℝ) :=
  ∑ i ∈ range p.r, p.coefficient i * z^i

theorem Frame.split_top (p : Frame) (z : ℝ) :
    p.determinant z = p.remainder z + p.coefficient p.r * z^p.r := by
  rw [Frame.polynomial,evaluate,sum_range_succ,Frame.remainder]

theorem Frame.lower_weight (p : Frame) (hz : 0 < z) {i : ℕ}
    (hi : i ∈ range p.r) : 0 ≤ p.coefficient i * z^i := by
  have h : i < p.r := mem_range.mp hi
  exact mul_nonneg (p.lower (by omega)) (pow_nonneg hz.le _)

theorem Frame.remainder_nonneg (p : Frame) (hz : 0 < z) : 0 ≤ p.remainder z :=
  sum_nonneg fun _ hi => p.lower_weight hz hi

theorem Frame.remainder_pos (hr : p.r=2*b+1) (hz : 0 < z) : 0 < p.remainder z := by
  apply sum_pos' (fun i hi => p.lower_weight hz hi)
  refine ⟨2*b,mem_range.mpr (by omega),?_⟩
  apply mul_pos _ (pow_pos hz _)
  rw [show ((2*b:ℕ):ℤ)=2*(b:ℤ) by omega]
  exact Frame.odd_positive hr

theorem Frame.even_det (hr : p.r=2*b) (hz : 0 < z) : 0 < p.determinant z := by
  rw [p.split_top]
  exact add_pos_of_nonneg_of_pos (p.remainder_nonneg hz)
    (mul_pos (Frame.even_positive hr) (pow_pos hz _))

theorem Frame.odd_det (hr : p.r=2*b+1) (hz : 0 < z) :
    -p.determinant z < -(p.coefficient p.r) * z^(2*b+1) := by
  rw [p.split_top,← hr,neg_mul,neg_lt_neg_iff]
  exact lt_add_of_pos_left _ (Frame.remainder_pos hr hz)

theorem Frame.value_top (hr : p.r=2*b+1) (hz : 0 < z) :
    p.mid b * z^b ≤ p.value z := by
  unfold Frame.value evaluate
  apply single_le_sum (f := fun i : ℕ => p.mid i * z^i) _ (mem_range.mpr (by omega))
  exact fun i _ => mul_nonneg (p.mid_nonneg i) (pow_nonneg hz.le i)

theorem Frame.value_pos (hr : p.r=2*b+1) (hz : 0 < z) :
    0 < p.value z :=
  (mul_pos (Frame.middle_pos hr) (pow_pos hz _)).trans_le (Frame.value_top hr hz)

end Patterns.Weighted.DimerSign
