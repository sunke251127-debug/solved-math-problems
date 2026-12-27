import Patterns.AxisFlowPhaseUnit
import Patterns.AxisFlowWaveDamping

/-!
# Centered factors and the cost of a real shift

A product adds variances. Restoring a drift
also adds its square to the second moment.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R : ℝ}
  {X Y U V A B D W G Z : ℂ}

def PhaseControl (X : ℂ) (t v : ℝ) : Prop := ‖X‖ ≤ 1 ∧ ‖X-1‖ ≤ t^2*v/2

theorem PhaseControl.mul (h : PhaseControl X t u) (h' : PhaseControl Y t v) :
    PhaseControl (X*Y) t (u+v) := by
  constructor
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.1).trans h'.1
  have hh := norm_add_le (X*(Y-1)) (X-1)
  rw [show X*(Y-1)+(X-1) = X*Y-1 by ring,norm_mul] at hh
  linarith only [hh,mul_le_of_le_one_left (norm_nonneg (Y-1)) h.1,h.2,h'.2]

def phaseDrift (X : ℂ) (t u : ℝ) := X*phaseUnit (u*t)

theorem PhaseControl.drift (h : PhaseControl X t v) (u : ℝ) :
    ‖phaseDrift X t u‖ ≤ 1 ∧
      ‖phaseDrift X t u-1-Complex.I*↑(u*t)‖ ≤ t^2*(v+u^2)/2 := by
  constructor
  · rw [phaseDrift,norm_mul,phase_norm_one,mul_one]
    exact h.1
  have hh := norm_add_le ((X-1)*phaseUnit (u*t))
    (phaseUnit (u*t)-1-Complex.I*↑(u*t))
  rw [show (X-1)*phaseUnit (u*t)+(phaseUnit (u*t)-1-Complex.I*↑(u*t)) =
      phaseDrift X t u-1-Complex.I*↑(u*t) by unfold phaseDrift; ring,
    norm_mul,phase_norm_one,mul_one] at hh
  linarith only [hh,h.2,phase_quad (u*t)]

theorem phase_shift (u v t : ℝ) :
    phaseUnit (u*t)*phaseUnit (v*t) = phaseUnit ((u+v)*t) := by
  rw [add_mul,phase_join]

theorem phase_weighted (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=1) (hz : x*u+y*v=0)
    (ha : ‖X-1-Complex.I*↑(u*t)‖ ≤ t^2*w/2)
    (hb : ‖Y-1-Complex.I*↑(v*t)‖ ≤ t^2*q/2) :
    ‖(x:ℂ)*X+y*Y-1‖ ≤ t^2*(x*w+y*q)/2 := by
  have hh := norm_add_le ((x:ℂ)*(X-1-Complex.I*↑(u*t))) ((y:ℂ)*(Y-1-Complex.I*↑(v*t)))
  have he : (x:ℂ)*(X-1-Complex.I*↑(u*t))+(y:ℂ)*(Y-1-Complex.I*↑(v*t)) =
      (x:ℂ)*X+y*Y-1 := by
    have hs' : (x:ℂ)+y=1 := by exact_mod_cast hs
    have hz' : (x:ℂ)*u+y*v=0 := by exact_mod_cast hz
    push_cast
    linear_combination -hs' - Complex.I*(t:ℂ)*hz'
  rw [he,norm_mul,norm_mul,Complex.norm_of_nonneg hx,Complex.norm_of_nonneg hy] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ha hx,mul_le_mul_of_nonneg_left hb hy]

end Patterns.Weighted.AxisFlow
