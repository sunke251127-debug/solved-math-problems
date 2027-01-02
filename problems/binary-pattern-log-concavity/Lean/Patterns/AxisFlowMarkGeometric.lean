import Patterns.AxisFlowMarkFree

/-!
# The variance coefficient of the free step

The phase error depends on the mean free length.
In the saddle range this is at most the width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem mark_free_control (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    MarkControl t (waveDelta x (arcPoint x t)) (phaseVar x) (phaseVar x)
      ((1+Density.geom x)*phaseVar x) := by
  obtain ⟨ha,hb⟩ := mark_free_norm hx hu t
  have hg := Density.geom_pos hx hu
  have hv : 0 ≤ phaseVar x := by unfold phaseVar; positivity
  have hh := ((mark_unit t).factor ha hg.le hb).scale (phaseVar x)
  simp only [abs_of_nonneg hv,mul_one] at hh
  rw [mark_free_eq hx hu]
  exact hh.relax le_rfl (by linarith only [hv])

theorem SaddlePoint.free_control (h : SaddlePoint c z x) (hr : h.range) (t : ℝ) :
    MarkControl t (↑(saddleTilt c.p x)*waveDelta x (arcPoint x t))
      (saddleTilt c.p x*phaseVar x) (|saddleTilt c.p x| * phaseVar x)
      (|saddleTilt c.p x| * c.p*phaseVar x) := by
  have hh := (mark_free_control h.center.1.1 h.center.1.2 t).scale (saddleTilt c.p x)
  have hg := Density.geom_pos h.center.1.1 h.center.1.2
  have hv : 0 ≤ phaseVar x := by unfold phaseVar; positivity
  apply hh.relax le_rfl
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.geom_bound hr)
    (abs_nonneg _)) hv

end Patterns.Weighted.AxisFlow
