import Patterns.AxisFlowSlopeBlocks

/-!
# Fixed error estimates for the rate determinant

Subtract the multiple of the central count before
expanding the determinant. This preserves the factor
that eventually becomes the denominator of the slope.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {k : ℕ} {c : Center} {F G H : ArcTriple}
  {a b d i j l m q o t u v w x y z B C D I E : ℝ}

namespace SlopeSample

variable (h : SlopeSample F G H B D C I E)
include h

theorem minor_size : AbsBound (rateMinor F H) (1/2) :=
  ((h.curvature.mul h.central_rate).sub (h.middle.mul h.rate_curv)).relax (by norm_num)

theorem minor_error :
    AbsBound (rateMinor F H-F.mid^2*(B*D-C)) (11/5*E) := by
  have hb := h.countCurv.centered h.b h.count
  have hd := h.rate.centered h.d h.count
  have hc := h.rateCurv.centered h.c h.count
  have hm := ((hb.mul h.central_rate).add ((h.middle.mul h.b).mul hd)).sub (h.middle.mul hc)
  rw [show rateMinor F H-F.mid^2*(B*D-C) =
    (F.curv-F.mid*B)*H.mid+F.mid*B*(H.mid-F.mid*D)-F.mid*(H.curv-F.mid*C) by
    unfold rateMinor; ring]
  exact hm.relax (by linarith only [h.size])

theorem rate_error (hy : AbsBound y (E/100)) :
    AbsBound (rateBlock F H y-F.mid^3*(B*D-C)) (5/2*E) := by
  have ht := (hy.mul h.curvature).mul h.minor_size
  have hs := (h.central_rate.mul h.countSkew).sub (h.middle.mul h.rateSkew)
  have hh := (h.countSkew.relax h.small).mul hs
  have he := ((h.middle.mul h.minor_error).sub ht).add hh
  rw [show rateBlock F H y-F.mid^3*(B*D-C) =
    F.mid*(rateMinor F H-F.mid^2*(B*D-C))-y*F.curv*rateMinor F H+
    F.skew*(H.mid*F.skew-F.mid*H.skew) by unfold rateBlock; ring]
  exact he.relax (by linarith only [h.size])

end SlopeSample

end Patterns.Weighted.AxisFlow
