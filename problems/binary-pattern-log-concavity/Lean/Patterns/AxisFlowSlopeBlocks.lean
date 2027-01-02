import Patterns.AxisFlowSlopeSample

/-!
# Factoring the two cancellations in the quartic

The count and rate readings give a determinant. The
move term is a difference of two squares with a smaller
correction involving the two central readings.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {k : ℕ} {c : Center} {F G H : ArcTriple}
  {a b d i j l m q o t u v w x y z B C D I E : ℝ}

def rateMinor (F H : ArcTriple) := F.curv*H.mid-F.mid*H.curv

def rateBlock (F H : ArcTriple) (y : ℝ) :=
  (F.mid-y*F.curv)*rateMinor F H+F.skew*(H.mid*F.skew-F.mid*H.skew)

def moveBlock (F G : ArcTriple) (y : ℝ) :=
  F.mid^2*G.skew^2-(G.mid*F.skew)^2+
    (F.mid*G.curv-G.mid*F.curv)*(2*F.mid*G.mid-y*(F.mid*G.curv+G.mid*F.curv))

def slopeBlock (v y : ℝ) (F G H : ArcTriple) :=
  2*F.mid*rateBlock F H y-v*moveBlock F G y

theorem quartic_blocks (k : ℕ) (t v : ℝ) (F G H : ArcTriple) :
    coreQuartic k t v F G H = ((k:ℝ)+1)/t^2*slopeBlock v (1/t^2) F G H := by
  unfold coreQuartic ArcTriple.pair slopeBlock rateBlock rateMinor moveBlock
  ring

theorem quartic_homogeneous (k : ℕ) (t v u : ℝ) (F G H : ArcTriple) :
    coreQuartic k t v (F.times u) (G.times u) (H.times u) = u^4*coreQuartic k t v F G H := by
  simp only [coreQuartic,ArcTriple.times_pair]
  simp only [ArcTriple.times]
  ring

end Patterns.Weighted.AxisFlow
