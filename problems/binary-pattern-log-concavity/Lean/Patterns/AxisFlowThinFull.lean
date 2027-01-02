import Patterns.AxisFlowThinContact

/-!
# The signed combination after Fourier normalization

The central scaling is strictly positive. The
same test is available on both orientations of
the length comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.thin_cap (h : SaddlePoint c z x) (hr : h.range)
    (hw : ThinChoice (slotsAt c) (firstOddAtLeast c.k) (Density.share c.p x z)
      (z/(c.p:ℝ)^2) w) (d : ArcSide) :
    (1-w)*(2*(h.full d .count).curv)+
      thinCoeff (slotsAt c) w*(h.full d .count).mid ≤ 0 := by
  have hz := h.weight
  have hk := hr.2.1
  have hj := le_firstOddAtLeast c.k
  have hg := hr.2.2.2.2.2.2.trans (FiniteAxis.le_odd (show 0 < c.p from c.hp) c.hk hz.le le_rfl hj
    (firstOddAtLeast_odd c.k))
  rw [h.score_eq (h.count_pos hr)] at hg
  have ht := (h.panel d).thin hz.le (h.count_pos hr) (by omega) hj (by positivity) hg
    hw.1 hw.2.1 hw.2.2.1
  rw [h.core_count hr d]
  change (1-w)*(2*(coreMass c z x*((h.panel d).basic c z (saddleScale c)).curv))+_ ≤ 0
  linarith only [mul_le_mul_of_nonneg_right ht (h.core_pos hr).le]

end Patterns.Weighted.AxisFlow
