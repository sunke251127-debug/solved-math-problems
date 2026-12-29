import Patterns.AxisFlowSlopeMinor

/-!
# The move term is stable under simultaneous perturbations

The central move and move curvature are small, so
their product is second order. Only the skew square
requires a first order estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {k : ℕ} {c : Center} {F G H : ArcTriple}
  {a b d i j l m q o t u v w x y z B C D I E : ℝ}

namespace SlopeSample

variable (h : SlopeSample F G H B D C I E)
include h

theorem square_error :
    AbsBound (G.skew^2-(F.mid*I)^2) (21/5*E) := by
  have ht := (h.moveSkew.centered h.i h.count).mul (h.moving.add (h.middle.mul h.i))
  rw [sq_sub_sq,mul_comm (G.skew+F.mid*I)]
  exact ht.relax (by linarith only [h.size])

theorem move_cross (hy : AbsBound y (E/100)) :
    AbsBound ((F.mid*G.curv-G.mid*F.curv)*(2*F.mid*G.mid-y*(F.mid*G.curv+G.mid*F.curv)))
      (E/20) := by
  have hf := h.middle.mul h.moveCurv
  have hg := h.move.mul h.curvature
  have hh : AbsBound (F.mid*G.curv-G.mid*F.curv) (1/50) :=
    (hf.sub hg).relax (by linarith only [h.small])
  have hk : AbsBound (F.mid*G.curv+G.mid*F.curv) (1/50) :=
    (hf.add hg).relax (by linarith only [h.small])
  have ht := ((show AbsBound 2 2 by norm_num [AbsBound]).mul h.middle).mul h.move
  exact (hh.mul (ht.sub (hy.mul hk))).relax (by linarith only [h.size])

theorem move_error (hy : AbsBound y (E/100)) :
    AbsBound (moveBlock F G y-F.mid^4*I^2) (5*E) := by
  have hm := h.middle.sq.mul h.square_error
  have hl := h.move.mul (h.countSkew.relax h.small)
  have hv := h.move.relax h.small
  have ht := (hv.mul (h.countSkew.relax h.small)).mul hl
  rw [show moveBlock F G y-F.mid^4*I^2 =
    F.mid^2*(G.skew^2-(F.mid*I)^2)-(G.mid*F.skew)*(G.mid*F.skew)+
      (F.mid*G.curv-G.mid*F.curv)*(2*F.mid*G.mid-y*(F.mid*G.curv+G.mid*F.curv)) by
    unfold moveBlock; ring]
  exact ((hm.sub ht).add (h.move_cross hy)).relax (by linarith only [h.size])

end SlopeSample

end Patterns.Weighted.AxisFlow
