import Patterns.AxisFlowWaveAngle

/-!
# Truncating an integral with a geometric envelope

Use the endpoint value for all but two powers.
The integral of the last two powers supplies a
width factor that stays small as x approaches one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

open scoped Real

theorem wave_error {F : ℂ → ℂ} (hx : 0 < x) (hu : x < 1) (hv : 0 ≤ u) (hp : u ≤ π)
    (hL : 0 ≤ L) (n : ℕ) (hf : Continuous (fun t => F (arcPoint x t)))
    (hd : ∀ t : ℝ, u ≤ |t| → |t| ≤ π →
      ‖F (arcPoint x t)‖ ≤ L*waveDecay x (arcPoint x t)^2) :
    ‖arcScan x n F-waveSlice x u n F‖ ≤ L*((1-x)/(1+x)) := by
  have ht : Continuous (fun t => arcPhase n t) := by unfold arcPhase; fun_prop
  have hg : Continuous (fun t => L*waveDecay x (arcPoint x t)^2) :=
    continuous_const.mul ((wave_decay_cont hx hu).pow 2)
  have he : ∀ t : ℝ, u ≤ |t| → |t| ≤ π →
      ‖F (arcPoint x t)*arcPhase n t‖ ≤ L*waveDecay x (arcPoint x t)^2 := by
    intro t hl hh
    rw [norm_mul,phase_norm,mul_one]
    exact hd t hl hh
  have hb := wave_restrict (hf.mul ht) hg (fun t => mul_nonneg hL (sq_nonneg _)) hv hp he
  rw [intervalIntegral.integral_const_mul,wave_decay_integral hx hu] at hb
  rw [arcScan,waveSlice,← sub_div,norm_div,norm_mul,Complex.norm_two,
    Complex.norm_of_nonneg Real.pi_pos.le,div_le_iff₀ (by positivity)]
  exact hb.trans_eq (by ring)

theorem wave_tail {F : ℂ → ℂ} (hx : 0 < x) (hu : x < 1) (hv : 0 ≤ u) (hp : u ≤ π)
    (hL : 0 ≤ L) (n : ℕ) (hk : 3 ≤ k) (hf : Continuous (fun t => F (arcPoint x t)))
    (hd : ∀ X : ℂ, ‖X‖ = x → ‖F X‖ ≤ L*waveDecay x X^(k-1)) :
    ‖arcScan x n F-waveSlice x u n F‖ ≤ L*waveCut x u^(k-3)*((1-x)/(1+x)) := by
  have hw : 0 < waveCut x u := (wave_decay hu (arc_norm hx.le u)).1
  apply wave_error hx hu hv hp (by positivity) n hf
  intro t hl hh
  apply (hd _ (arc_norm hx.le t)).trans
  rw [show k-1=k-3+2 by omega,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (wave_decay hu (arc_norm hx.le t)).1.le (wave_cut hx hu hv hl hh) _)
      (sq_nonneg _)) hL

end Patterns.Weighted.AxisFlow
