import Patterns.AxisFlowFrameMass

/-!
# Exact central integrands with the large factors removed

Each branch uses the power of one centered root
and a geometric power of degree at most two.
The length index occurs only in the balance
condition used to prove the identity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

def frameAmp (w : WavePart) (m : WaveMode) (d : ArcSide) (c : Center)
    (z x t : ℝ) (A B : ℂ) :=
  let X := arcPoint x t
  let U := phaseNative c.p x z t A
  let V := phaseNative c.p x z t B
  w.form (saddleScale c) (A*phaseUnit (AxisPressure.speed c.p z x*t))
    (m.level d c z x X (U-V) U) (m.step c x X (U-V) U) /
      ((U-V)*(frameEdge c z x:ℂ))

def frameRead (w : WavePart) (m : WaveMode) (d : ArcSide) (c : Center)
    (z x t : ℝ) (A B : ℂ) :=
  framePower c x z t A*frameAmp w m d c z x t A B

theorem frame_clear {F G : ℂ} (he : G ≠ 0) (hh : X*Y*Z*G = U*V) :
    X*Y*F/D*Z = U*(V*(F/(D*G))) := by
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
    _ = X*Y*Z*G*(F*D⁻¹*G⁻¹) := by
      rw [show X*Y*Z*G*(F*D⁻¹*G⁻¹) = X*Y*F*D⁻¹*Z*(G*G⁻¹) by ring,mul_inv_cancel₀ he,mul_one]
    _ = _ := by rw [hh]; ring

theorem SaddlePoint.frame_branch (h : SaddlePoint c z x) (w : WavePart) (m : WaveMode)
    (d : ArcSide) (t : ℝ) (A B : ℂ) :
    phaseLeading w m d c z x t A B*arcPhase c.n t =
      (waveMass c z x c.k:ℂ)*frameRead w m d c z x t A B := by
  have he := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le h.frame_edge).ne'
  simp only [phaseLeading,frameRead,frameAmp,WavePart.contribution,h.frame_y]
  exact frame_clear he (h.frame_identity t A)

end Patterns.Weighted.AxisFlow
