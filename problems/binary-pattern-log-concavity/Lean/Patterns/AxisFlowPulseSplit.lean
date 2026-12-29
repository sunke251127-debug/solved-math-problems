import Patterns.AxisFlowPulseValue

/-!
# The centered square in the finite comparison

A root contributes the square of its displacement
from the unit step plus the requested threshold.
The identity with a cleared denominator holds even
when the two roots coincide.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

def pulseChange (r b : ℝ) (Y : ℂ) := -(r:ℂ)*(Y-1)^2-(b:ℂ)*Y

def pulseTerm (j : ℕ) (r b : ℝ) (U T A : ℂ) :=
  A^j*(A+T)*pulseChange r b (A*U)

theorem pulse_split (hs : S=A+B) (hz : Z= -(A*B)) (j : ℕ) (r b : ℝ) (U T : ℂ) :
    (A-B)*pulsePoly j r b U S Z T =
      pulseTerm j r b U T A-pulseTerm j r b U T B := by
  unfold pulsePoly pulseTerm pulseChange
  have h₁ := wave_value_split hs hz T (j+1)
  have h₂ := wave_value_split hs hz T (j+2)
  rw [pow_succ A j,pow_succ B j] at h₁
  rw [pow_add A j 2,pow_add B j 2] at h₂
  linear_combination -(r:ℂ)*wave_value_split hs hz T j +
    (2*r-b:ℂ)*U*h₁ - (r:ℂ)*U^2*h₂

theorem pulse_both (hs : S=A+B) (hz : Z= -(A*B)) (hn : A ≠ B)
    (j : ℕ) (r b : ℝ) (U T : ℂ) :
    pulsePoly j r b U S Z T =
      pulseTerm j r b U T A/(A-B)+pulseTerm j r b U T B/(B-A) := by
  rw [show B-A= -(A-B) by ring,div_neg,← sub_eq_add_neg,← sub_div,
    ← pulse_split hs hz,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]

end Patterns.Weighted.AxisFlow
