import Patterns.AxisFlowPulseTime

/-!
# Scaling the dimer recursion without choosing a root

Scaling the ordinary and double tiles by H and H²
multiplies the value of an r-site row by H^r. This
identity includes repeated roots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

theorem pulse_scale_f (S Z H : ℂ) (j : ℕ) :
    waveF (S*H) (Z*H^2) (j+1) = H^j*waveF S Z (j+1) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [waveF]
  | one => simp [waveF,mul_comm]
  | more j h₀ h₁ =>
    rw [waveF_step _ _ (j+1),waveF_step S Z (j+1),h₀,h₁,pow_succ H j,pow_add H j 2]
    ring

theorem pulse_scale (S Z T H : ℂ) (j : ℕ) :
    waveValue (S*H) (Z*H^2) (T*H) j = H^j*waveValue S Z T j := by
  cases j with
  | zero => simp [waveValue,waveF]
  | succ j =>
    rw [waveValue,waveValue,pulse_scale_f S Z H (j+1),pulse_scale_f S Z H j,pow_succ H j]
    ring

def pulsePoly (j : ℕ) (r b : ℝ) (U S Z T : ℂ) :=
  -(r:ℂ)*waveValue S Z T j+(2*r-b:ℂ)*U*waveValue S Z T (j+1)-
    (r:ℂ)*U^2*waveValue S Z T (j+2)

theorem pulse_poly_scale (j : ℕ) (r b : ℝ) (U S Z T H : ℂ) :
    pulsePoly j r b U (S*H) (Z*H^2) (T*H) =
      H^j*pulsePoly j r b (H*U) S Z T := by
  unfold pulsePoly
  rw [pulse_scale,pulse_scale,pulse_scale,pow_succ H j,pow_add H j 2]
  ring

end Patterns.Weighted.AxisFlow
