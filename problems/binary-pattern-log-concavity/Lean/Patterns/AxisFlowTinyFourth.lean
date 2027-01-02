import Patterns.AxisFlowTinyEnvelope

/-!
# Fourth order cancellation of the two rotations

Add the Taylor remainders at opposite angles.
The first and third powers cancel before any
absolute values are taken.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_fourth (t : ℝ) :
    ‖phaseUnit t-1-Complex.I*t-(Complex.I*t)^2/2-(Complex.I*t)^3/6‖ ≤ |t|^4/24 := by
  have hr := phase_rest_bound (X:=Complex.I*t) (by simp) 4
  norm_num [phaseRest,phaseUnit,norm_mul,Nat.factorial] at hr ⊢
  exact hr

theorem tiny_even (t : ℝ) :
    ‖phaseUnit t+phaseUnit (-t)-2+↑(t^2:ℝ)‖ ≤ t^4/12 := by
  have hn := norm_add_le (phaseUnit t-1-Complex.I*t-(Complex.I*t)^2/2-(Complex.I*t)^3/6)
    (phaseUnit (-t)-1-Complex.I*↑(-t:ℝ)-(Complex.I*↑(-t:ℝ))^2/2-(Complex.I*↑(-t:ℝ))^3/6)
  have he : phaseUnit t-1-Complex.I*t-(Complex.I*t)^2/2-(Complex.I*t)^3/6+
      (phaseUnit (-t)-1-Complex.I*↑(-t:ℝ)-(Complex.I*↑(-t:ℝ))^2/2-(Complex.I*↑(-t:ℝ))^3/6) =
        phaseUnit t+phaseUnit (-t)-2+↑(t^2:ℝ) := by
    push_cast
    linear_combination -(t:ℂ)^2*Complex.I_sq
  rw [he] at hn
  have hm := tiny_fourth (-t)
  rw [abs_neg] at hm
  have hh : |t|^4 = t^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]
  linarith only [hn,tiny_fourth t,hm,hh]

theorem tiny_clock (t : ℝ) :
    ‖-phaseUnit (-t)*(phaseUnit t-1)^2-↑(t^2:ℝ)‖ ≤ t^4/12 := by
  have hp : phaseUnit (-t)*phaseUnit t = 1 := by
    rw [← phase_join,neg_add_cancel]
    simp [phaseUnit]
  rw [show -phaseUnit (-t)*(phaseUnit t-1)^2-↑(t^2:ℝ) =
      -(phaseUnit t+phaseUnit (-t)-2+↑(t^2:ℝ)) by
        linear_combination (2-phaseUnit t)*hp,norm_neg]
  exact tiny_even t

end Patterns.Weighted.AxisFlow
