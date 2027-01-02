import Patterns.AxisFlowCentralProjection

/-!
# Writing each model as a mass and two derivatives

The count level is constant. Every other nonzero
reading has a quadratic term, and only the rate
curvature has a fourth power. The derivative terms
can be evaluated entirely at the endpoint.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Filter MeasureTheory

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ} {f φ : ℝ → ℝ}

open scoped Real

def centralSecond (i : WavePart) (m : WaveMode) (o : ArcSide) (c : Center) (z x : ℝ) :=
  match i,m with
  | .mid,.count => 0
  | _,_ => i.read (slopeModel o c z x m)

def centralFourth (i : WavePart) (m : WaveMode) (o : ArcSide) (c : Center) (z x : ℝ) :=
  match i,m with
  | .curv,.rate => countTarget (focusDrift c z x)*slopeCurve o c z x
  | _,_ => 0

def centralGaussian (e a b d u : ℝ) :=
  bellHeight e*(a*bellModel u-b*((1-u^2)*bellModel u)-d*((3*u^2-u^4)*bellModel u))

theorem central_half (X : ℂ) : X/2=X*(↑(1/2:ℝ):ℂ) := by push_cast; ring

theorem central_moments (i : WavePart) (m : WaveMode) (o : ArcSide) (c : Center)
    (z x u : ℝ) :
    (centralModel i m o c z x u).re = centralGaussian (Density.share c.p x z)
      (i.read (slopeModel o c z x m)) (centralSecond i m o c z x) (centralFourth i m o c z x) u := by
  cases i <;> cases m <;>
    simp only [centralModel,centralForm,centralLeft,centralRight,modelLevel,modelStep,
      centralF,centralJ,centralMass,centralSecond,centralFourth,centralGaussian,
      WavePart.read,slopeModel,countTarget,rateTarget,moveTarget,central_half,sq,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      Complex.one_re,Complex.one_im,Complex.zero_re,Complex.zero_im,zero_mul,mul_zero,
      one_mul,mul_one,zero_add,add_zero,sub_zero,zero_sub,neg_zero] <;> ring

end Patterns.Weighted.AxisFlow
