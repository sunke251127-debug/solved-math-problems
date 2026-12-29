import Patterns.AxisFlowCentralEnvelope

/-!
# Amplitude coordinates for the three modes

The two inputs of a reading are its level and the
scaled slope between consecutive slots. Only the
rate mode has a nonzero slope.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

def centralF : WaveMode → ℂ → ℂ → ℂ → ℂ → ℂ
  | .count, L, _, _, _ => L
  | .move, L, M, _, _ => L*M
  | .rate, L, _, H, E => L*H+E

def centralJ : WaveMode → ℂ → ℂ → ℂ
  | .rate, L, R => L*R
  | _, _, _ => 0

def centralMove (o : ArcSide) (c : Center) (z x t : ℝ) :=
  (slopeUnit c z x:ℂ)*waveMove o c x (arcPoint x t)

def centralLevel (m : WaveMode) (o : ArcSide) (c : Center) (z x t : ℝ) (A B : ℂ) :=
  let U := phaseNative c.p x z t A
  let V := phaseNative c.p x z t B
  centralF m (bellLead c z x t A B) (centralMove o c z x t)
    (waveMain o c z x (arcPoint x t) (U-V)) (centralEdge c z x t A B)

def centralStep (m : WaveMode) (c : Center) (z x t : ℝ) (A B : ℂ) :=
  let U := phaseNative c.p x z t A
  let V := phaseNative c.p x z t B
  centralJ m (bellLead c z x t A B)
    ((saddleScale c:ℂ)*waveLine c.p x (arcPoint x t) (U-V))

def centralMass (c : Center) (z x u : ℝ) :=
  bellHeight (Density.share c.p x z)*bellModel u

def modelLevel (m : WaveMode) (o : ArcSide) (c : Center) (z x u : ℝ) :=
  centralF m (centralMass c z x u) (Complex.I*↑(o.orient*u))
    (↑(slopeCurve o c z x*u^2):ℂ) 0

def modelStep (m : WaveMode) (c : Center) (z x u : ℝ) :=
  centralJ m (centralMass c z x u) (Complex.I*↑(-(slopeGain c z x*u)))

end Patterns.Weighted.AxisFlow
