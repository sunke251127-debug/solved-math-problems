import Patterns.AxisFlowCentralForm

/-!
# Factoring the common denominator

The same normalized power multiplies both inputs of
the linear form. No inverse of the boundary numerator
is introduced.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

def centralBase (c : Center) (z x t : ℝ) (A B : ℂ) :=
  let U := phaseNative c.p x z t A
  let V := phaseNative c.p x z t B
  framePower c x z t A/((U-V)*(frameEdge c z x:ℂ))

theorem central_base (c : Center) (z x t : ℝ) (A B : ℂ) :
    centralBase c z x t A B*(phaseNative c.p x z t A+boundary c) =
      bellLead c z x t A B := by
  simp only [centralBase,framePower,bellLead,bellFactor,bellFront,div_eq_mul_inv]
  ring

theorem central_level (m : WaveMode) (o : ArcSide) (c : Center) (z x t : ℝ) (A B : ℂ) :
    let U := phaseNative c.p x z t A
    let V := phaseNative c.p x z t B
    ((m.normalizer c z x:ℂ)*centralBase c z x t A B)*
      m.level o c z x (arcPoint x t) (U-V) U = centralLevel m o c z x t A B := by
  cases m <;> simp only [WaveMode.normalizer,WaveMode.level,centralLevel,centralF,
    centralMove,central_amp,← central_base,centralEdge,centralBase,Complex.ofReal_one,
    div_eq_mul_inv] <;> ring

theorem central_step (m : WaveMode) (c : Center) (z x t : ℝ) (A B : ℂ) :
    let U := phaseNative c.p x z t A
    let V := phaseNative c.p x z t B
    ((m.normalizer c z x:ℂ)*centralBase c z x t A B)*
      ((saddleScale c:ℂ)*m.step c x (arcPoint x t) (U-V) U) = centralStep m c z x t A B := by
  cases m <;> simp only [WaveMode.normalizer,WaveMode.step,centralStep,centralJ,
    ← central_base,Complex.ofReal_one] <;> ring

end Patterns.Weighted.AxisFlow
