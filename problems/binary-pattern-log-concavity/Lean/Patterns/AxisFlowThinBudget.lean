import Patterns.AxisFlowThinTail

/-!
# One power estimate for both count coordinates

On the intermediate interval the power provides
forty-six degrees of decay. Four are spent on
the amplitude, leaving an integrable majorant.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

variable {h : SaddlePoint c z x}

theorem ThinSector.curv_tail (b : ThinSector h t A B) (hu : 10 ≤ waveSD c z x*t)
    (d : ArcSide) :
    let m := ‖A‖^(slotsAt c-1)
    let y := thinPower (slotsAt c) (Density.share c.p x z)
    ‖h.atAngle d .curv .count t‖ ≤
      m*(focusBudget (focusDrift c z x)*(waveSD c z x*t/10)^4)+m*(4*slotsAt c*y) := by
  dsimp only
  rw [b.both]
  apply (norm_add_le _ _).trans
  refine add_le_add (b.curv_main hu d) ?_
  have ht := (thin_curvature d c z x t b.unit.2 A).trans
    (mul_le_mul_of_nonneg_right b.coefficients.2 (by positivity))
  rw [norm_mul,Complex.norm_two] at ht
  linarith only [ht]

def thinBudget (g y : ℝ) := 5000*(1+g+y)

theorem thin_tail (hu : 10 ≤ u) (hg : 0 ≤ g) (hy : 0 ≤ y) (hm : 0 ≤ M)
    (hh : M*(u/10)^46 ≤ 5/10^14)
    (ha : x ≤ M*(4400*(1+g)*(u/10)^4)+2*M*y) :
    x ≤ 0+5/10^14*thinBudget g y*(10/u)^42 := by
  have hv : 1 ≤ (u/10)^4 := one_le_pow₀ (by linarith only [hu])
  have hb : x-0 ≤ M*(thinBudget g y*(u/10)^4) := by
    rw [thinBudget]
    linarith only [ha,mul_le_mul_of_nonneg_left hv (show 0 ≤ M*y by positivity),
      show 0 ≤ M*g*(u/10)^4 by positivity,show 0 ≤ M*(u/10)^4 by positivity,
      show 0 ≤ M*y*(u/10)^4 by positivity]
  apply track_divide (by linarith only [hu]) _ le_rfl
  apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (u/10)^46)).trans
  rw [mul_right_comm M]
  exact mul_le_mul_of_nonneg_right hh (by unfold thinBudget; positivity)

end Patterns.Weighted.AxisFlow
