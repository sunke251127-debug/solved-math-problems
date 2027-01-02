import Patterns.AxisFlowWavePoisson

/-!
# The exact width of the squared geometric envelope

On the full circle the mass of two free factors
is exactly two pi times the ratio of one minus
the radius to one plus the radius.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

open scoped Real

theorem wave_decay_cont (hx : 0 < x) (hu : x < 1) :
    Continuous (fun t => waveDecay x (arcPoint x t)) := by
  unfold waveDecay
  apply Continuous.div continuous_const _ (fun t => norm_ne_zero_iff.mpr (wave_unit_ne hx hu t))
  unfold arcPoint
  fun_prop

theorem wave_decay_integral (hx : 0 < x) (hu : x < 1) :
    (∫ t in -π..π, waveDecay x (arcPoint x t)^2) = 2*π*((1-x)/(1+x)) := by
  have ht : IntervalIntegrable (fun t => ((1-arcPoint x t)⁻¹).re) volume (-π) π :=
    (Complex.continuous_re.comp (wave_unit_cont hx hu)).intervalIntegrable _ _
  have he (t : ℝ) := wave_poisson hx hu (arc_norm hx.le t)
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (ht.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,wave_re_integral hx hu,intervalIntegral.integral_const,
    smul_eq_mul]
  ring

theorem wave_domination {F : ℂ → ℂ} (hx : 0 < x) (hu : x < 1) (n : ℕ)
    (h : ∀ X, ‖X‖ = x → ‖F X‖ ≤ L*waveDecay x X^2) :
    ‖arcScan x n F‖ ≤ L*((1-x)/(1+x)) := by
  have hw : IntervalIntegrable (fun t => L*waveDecay x (arcPoint x t)^2) volume (-π) π :=
    (continuous_const.mul ((wave_decay_cont hx hu).pow 2)).intervalIntegrable _ _
  have hb : ‖∫ t in -π..π, F (arcPoint x t)*arcPhase n t‖ ≤
      ∫ t in -π..π, L*waveDecay x (arcPoint x t)^2 := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos]) _ hw
    apply Eventually.of_forall
    intro t _
    rw [norm_mul,phase_norm,mul_one]
    exact h _ (arc_norm hx.le t)
  rw [intervalIntegral.integral_const_mul,wave_decay_integral hx hu] at hb
  rw [arcScan,norm_div,norm_mul,Complex.norm_two,Complex.norm_of_nonneg Real.pi_pos.le,
    div_le_iff₀ (by positivity)]
  linarith only [hb]

end Patterns.Weighted.AxisFlow
