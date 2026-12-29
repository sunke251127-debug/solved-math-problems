import Patterns.AxisFlowTinySpeed

/-!
# Replacing a free step by a unit complex number

Extract the initial rotation first. Only the geometric
tail contributes to the error, even after raising the
free step to a power.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_triangle (X Y Z : ℂ) : ‖X-Z‖ ≤ ‖X-Y‖+‖Y-Z‖ := by
  simpa only [dist_eq_norm] using dist_triangle X Y Z

theorem tiny_rotate (hx : 0 < x) (hu : x ≤ 1/1000000000) (ht : 0 ≤ t) :
    ‖phaseFree x t-phaseUnit t‖ ≤ t/10000 := by
  have hh : x < 1 := by linarith only [hu]
  have hd := phase_free_den hx hh t
  change phaseFree x t*(1-(x:ℂ)*phaseUnit t) = _ at hd
  have he : phaseFree x t-phaseUnit t =
      (x:ℂ)*phaseUnit t*(phaseFree x t-1) := by
    linear_combination hd
  have hm : ‖phaseFree x t-phaseUnit t‖ = x*‖phaseFree x t-1‖ := by
    conv_lhs => rw [he]
    rw [norm_mul,norm_mul,Complex.norm_of_nonneg hx.le,phase_norm_one,mul_one]
  have ha := tiny_triangle (phaseFree x t) (phaseUnit t) 1
  have hb := phase_unit_le t
  rw [abs_of_nonneg ht] at hb
  linarith only [hm,ha,hb,ht,mul_le_mul_of_nonneg_right hu (norm_nonneg (phaseFree x t-1))]

theorem tiny_rotations (hx : 0 < x) (hu : x ≤ 1/1000000000) (ht : 0 ≤ t)
    (n : ℕ) : ‖phaseFree x t^n-phaseUnit ((n:ℝ)*t)‖ ≤ n*(t/10000) := by
  have hh : x < 1 := by linarith only [hu]
  have ha : ‖phaseFree x t‖ ≤ 1 := by
    rw [phase_free_norm hx hh]
    exact (wave_decay hh (arc_norm hx.le t)).2
  rw [← phase_power]
  cases n with
  | zero => simp
  | succ k =>
    have hd := bell_telescope zero_le_one ha (phase_norm_one t).le (tiny_rotate hx hu ht) k
    simpa using hd

end Patterns.Weighted.AxisFlow
