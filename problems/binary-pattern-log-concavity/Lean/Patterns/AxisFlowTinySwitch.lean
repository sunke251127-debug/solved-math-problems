import Patterns.AxisFlowTinyFourth

/-!
# Effect of the leading root on the squared difference

The rotated root and the bare rotation are in the
closed unit disk. Subtracting their squared differences
therefore costs at most four times the displacement.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_square (ha : ‖A‖ ≤ 1) (ht : ‖U‖ = 1) :
    ‖(A*U-1)^2-(U-1)^2‖ ≤ 4*‖A-1‖ := by
  have hh : ‖A*U-1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,ht,norm_one]
    linarith only [ha]
  have hn : ‖U-1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [ht,norm_one]
    norm_num
  rw [show (A*U-1)^2-(U-1)^2 = (A*U-1+(U-1))*((A-1)*U) by ring,
    norm_mul,norm_mul,ht,mul_one]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith only [hh,hn]))
    (norm_nonneg _)

theorem tiny_switch (ha : ‖A‖ ≤ 1) (t : ℝ) :
    ‖-phaseUnit (-t)*(A*phaseUnit t-1)^2-↑(t^2:ℝ)‖ ≤ 4*‖A-1‖+t^4/12 := by
  apply (tiny_triangle _ (-phaseUnit (-t)*(phaseUnit t-1)^2) _).trans
  rw [← mul_sub,norm_mul,norm_neg,phase_norm_one,one_mul]
  exact add_le_add (tiny_square ha (phase_norm_one t)) (tiny_clock t)

theorem tiny_change (hr : 0 ≤ R) (hb : 0 ≤ b) (hl : b ≤ 2)
    (ha : ‖A‖ ≤ 1) (t : ℝ) :
    ‖phaseUnit (-t)*pulseChange R b (A*phaseUnit t)-↑(R*t^2:ℝ)‖ ≤
      R*(4*‖A-1‖+t^4/12)+2 := by
  have he : phaseUnit (-t)*pulseChange R b (A*phaseUnit t)-↑(R*t^2:ℝ) =
      (R:ℂ)*(-phaseUnit (-t)*(A*phaseUnit t-1)^2-↑(t^2:ℝ))-
        (b:ℂ)*phaseUnit (-t)*(A*phaseUnit t) := by
    unfold pulseChange
    push_cast
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  refine add_le_add ?_ ?_
  · rw [norm_mul,Complex.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (tiny_switch ha t) hr
  rw [norm_mul,norm_mul,norm_mul,phase_norm_one,phase_norm_one,Complex.norm_of_nonneg hb,
    mul_one,mul_one]
  exact (mul_le_of_le_one_right hb ha).trans hl

end Patterns.Weighted.AxisFlow
