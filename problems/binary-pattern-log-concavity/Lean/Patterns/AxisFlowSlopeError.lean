import Patterns.AxisFlowSlopeMoveError

/-!
# An absolute error in the signed expression

The reference coefficient v has magnitude at most
1/45. The estimate allows a small relative change
in the prefactor due to the integer slot shifts.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {k : ℕ} {c : Center} {F G H : ArcTriple}
  {a b d i j l m q o t u v w x y z B C D I E : ℝ}

def slopeTarget (B D C I v : ℝ) := 2*(B*D-C)-v*I^2

namespace SlopeSample

variable (h : SlopeSample F G H B D C I E)
include h

theorem target_size (hv : AbsBound v (1/45)) :
    AbsBound (slopeTarget B D C I v) 1 := by
  have hh := (show AbsBound 2 2 by norm_num [AbsBound]).mul ((h.b.mul h.d).sub h.c)
  exact (hh.sub (hv.mul h.i.sq)).relax (by norm_num)

theorem block_error (hv : AbsBound v (1/45)) (hy : AbsBound y (E/100)) :
    AbsBound (slopeBlock v y F G H-F.mid^4*slopeTarget B D C I v) (11/2*E) := by
  have hh := ((show AbsBound 2 2 by norm_num [AbsBound]).mul h.middle).mul (h.rate_error hy)
  have hm := hv.mul (h.move_error hy)
  rw [show slopeBlock v y F G H-F.mid^4*slopeTarget B D C I v =
    2*F.mid*(rateBlock F H y-F.mid^3*(B*D-C))-v*(moveBlock F G y-F.mid^4*I^2) by
    unfold slopeBlock slopeTarget; ring]
  exact (hh.sub hm).relax (by linarith only [h.size])

theorem weighted_error (hv : AbsBound v (1/45)) (hy : AbsBound y (E/100))
    (ha : AbsBound (a-1) (E/100)) :
    AbsBound (a*slopeBlock v y F G H-F.mid^4*slopeTarget B D C I v) (6*E) := by
  have hu : AbsBound a (101/100) :=
    (ha.near (show AbsBound 1 1 by norm_num [AbsBound])).relax (by linarith only [h.small])
  have ht := hu.mul (h.block_error hv hy)
  have he := ha.mul ((h.middle.sq.sq).mul (h.target_size hv))
  rw [show a*slopeBlock v y F G H-F.mid^4*slopeTarget B D C I v =
    a*(slopeBlock v y F G H-F.mid^4*slopeTarget B D C I v)+
      (a-1)*((F.mid^2)^2*slopeTarget B D C I v) by ring]
  exact (ht.add he).relax (by linarith only [h.size])

end SlopeSample

end Patterns.Weighted.AxisFlow
