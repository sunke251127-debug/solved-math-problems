import Patterns.AxisFlowCubicLine

/-!
# A variance bound for the remainder of the line

After multiplication by the tilt, both errors are
bounded by the same constant times their respective
shares of the full variance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem cubic_line_cost (ha : 0 ≤ a) (he : 0 ≤ e) (hw : 0 ≤ w)
    (ht : 0 ≤ t) (hd : a*w ≤ 5/4) (hv : 0 ≤ v+e*b) (hs : v+e*b ≤ s)
    (hf : ‖X‖ ≤ 8*w^2*t^3*v) (ho : ‖Y‖ ≤ 8*w^2*t^3*b) :
    a*‖X+(e:ℂ)*Y‖ ≤ 10*(w*t)*s*t^2 := by
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha).trans
  rw [norm_mul,Complex.norm_of_nonneg he]
  linarith only [mul_le_mul_of_nonneg_left hf ha,
    mul_le_mul_of_nonneg_left ho (mul_nonneg ha he),
    mul_le_mul_of_nonneg_right hd
      (mul_nonneg (mul_nonneg hw (by positivity : 0 ≤ t^3)) hv),
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ w*t^3)]

theorem SaddlePoint.cubic_line_bound (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (ht : 0 ≤ t) (hb : (c.p:ℝ)*|t| ≤ 2)
    (hh : PhysicalPair c.p x z t U V) :
    ‖cubicError (waveLine c.p x (arcPoint x t) (U-V)) (-slopeBeta c z x) (-slopeBend c z x) t‖ ≤
      10*((c.p:ℝ)*t)*slopeSpread c z x*t^2 := by
  have hp : 0 < c.p := c.hp
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨hv,hw,hg,hl⟩ := h.mark_variances hr
  rw [markVar] at hv hw hl
  have he := (Density.share_bounds hp hx hu h.weight).1
  rw [h.cubic_line_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact cubic_line_cost (abs_nonneg _) he.le (by positivity) ht (h.cubic_tilt hr hk)
    (add_nonneg (hv.trans hw) hv) hl (cubic_free hx hu ht (h.geom_bound hr))
    (cubic_ordinary hp hx hu h.weight h.loss ht hb hg hh)

end Patterns.Weighted.AxisFlow
