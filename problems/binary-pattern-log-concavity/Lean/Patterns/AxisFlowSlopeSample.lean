import Patterns.AxisFlowSlopeBound

/-!
# A simultaneous error budget for the integral coordinates

B is the count curvature. The central and curvature
readings of the rate are D and C. Only the skew
coordinate I survives in the move term.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {k : ℕ} {c : Center} {F G H : ArcTriple}
  {a b d i j l m q o t u v w x y z B C D I E : ℝ}

structure SlopeSample (F G H : ArcTriple) (B D C I E : ℝ) : Prop where
  small : E ≤ 1/100
  count : AbsBound (F.mid-1) E
  countCurv : AbsBound (F.curv-B) E
  countSkew : AbsBound F.skew E
  move : AbsBound G.mid E
  moveCurv : AbsBound G.curv E
  moveSkew : AbsBound (G.skew-I) E
  rate : AbsBound (H.mid-D) E
  rateCurv : AbsBound (H.curv-C) E
  rateSkew : AbsBound H.skew E
  b : AbsBound B (13/25)
  d : AbsBound D (1/8)
  c : AbsBound C (1/3)
  i : AbsBound I (101/100)

namespace SlopeSample

variable (h : SlopeSample F G H B D C I E)
include h

theorem size : 0 ≤ E := h.count.nonneg

theorem middle : AbsBound F.mid (101/100) :=
  (h.count.near (show AbsBound 1 1 by norm_num [AbsBound])).relax (by linarith only [h.small])

theorem lower : 99/100 ≤ F.mid := by
  linarith only [h.count.limits.1,h.small]

theorem curvature : AbsBound F.curv (53/100) :=
  (h.countCurv.near h.b).relax (by linarith only [h.small])

theorem central_rate : AbsBound H.mid (7/50) :=
  (h.rate.near h.d).relax (by linarith only [h.small])

theorem rate_curv : AbsBound H.curv (7/20) :=
  (h.rateCurv.near h.c).relax (by linarith only [h.small])

theorem moving : AbsBound G.skew (51/50) :=
  (h.moveSkew.near h.i).relax (by linarith only [h.small])

end SlopeSample

end Patterns.Weighted.AxisFlow
