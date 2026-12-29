import Patterns.AxisFlowCentralMode

/-!
# Linear forms for the three readings

Replace the unscaled neighboring difference by its
product with the square root of the slot count. This
removes every large power from the coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

def centralLeft : WavePart → ℂ → ℂ → ℂ
  | .mid, Y, _ => Y
  | .curv, _, Z => -Z^2/2
  | .skew, Y, Z => (Y+1)*Z/2

def centralRight : WavePart → ℂ → ℂ → ℂ
  | .mid, _, _ => 0
  | .curv, Y, Z => -((Y+1)*Z/2)
  | .skew, Y, _ => (Y^2+1)/2

def centralForm (w : WavePart) (Y Z F J : ℂ) :=
  centralLeft w Y Z*F+centralRight w Y Z*J

theorem central_form (w : WavePart) (l : ℝ) (X Y F J : ℂ) :
    X*w.form l Y F J = centralForm w Y (bellDiff l Y) (X*F) (X*((l:ℂ)*J)) := by
  cases w <;> simp only [WavePart.form,centralForm,centralLeft,centralRight,bellDiff] <;> ring

def centralModel (w : WavePart) (m : WaveMode) (o : ArcSide) (c : Center) (z x u : ℝ) :=
  centralForm w 1 (Complex.I*↑(focusDrift c z x*u)) (modelLevel m o c z x u) (modelStep m c z x u)

end Patterns.Weighted.AxisFlow
