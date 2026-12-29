import Patterns.AxisFlowTinyPair

/-!
# A centered step with a phase shift

The cost contains three contributions from the
centered factors, the phase displacement and the
absolute third power of the drift.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

def tinyPrice (g d : ℝ) := 7/20*g+g*|d|+|d|^3/6

theorem tiny_shift (hg : 0 ≤ g) (ht : 0 ≤ t) (hy : 0 ≤ y) (hu : y ≤ g)
    (ha : ‖X-1+↑(t^2*(g+y)/2:ℝ)‖ ≤ 7/20*t*(t^2*g)) (d : ℝ) :
    ‖bellRem (phaseDrift X t d) (d*t) (t^2*(g+y+d^2))‖ ≤ t^3*tinyPrice g d := by
  have he : bellRem (phaseDrift X t d) (d*t) (t^2*(g+y+d^2)) =
      (X-1+↑(t^2*(g+y)/2:ℝ))*phaseUnit (d*t)+bellRem (phaseUnit (d*t)) (d*t) ((d*t)^2)-
        (↑(t^2*(g+y)/2:ℝ):ℂ)*(phaseUnit (d*t)-1) := by
    unfold bellRem phaseDrift
    push_cast
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_mul,phase_norm_one,mul_one,norm_mul,
    Complex.norm_of_nonneg (by positivity : 0 ≤ t^2*(g+y)/2),tinyPrice]
  have hh := phase_unit_le (d*t)
  have hm := bell_unit (d*t)
  rw [abs_mul,abs_of_nonneg ht] at hh hm
  linarith only [ha,hm,mul_le_mul_of_nonneg_left hh (show 0 ≤ t^2*(g+y) by positivity),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ |d| * t^3 by positivity)]

end Patterns.Weighted.AxisFlow
