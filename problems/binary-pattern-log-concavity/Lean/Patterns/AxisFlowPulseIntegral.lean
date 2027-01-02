import Patterns.AxisFlowPulseCircle

/-!
# The one-sided integral in standard deviation units

The factor relating the real integral to the
original score test is strictly positive. The
upper limit still represents the whole semicircle.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

def pulseRead (c : Center) (z x b u : ℝ) := (pulseWave c z x b (u/waveSD c z x)).re

def pulseEnd (c : Center) (z x : ℝ) := waveSD c z x*π

def pulseArea (c : Center) (z x b : ℝ) :=
  ∫ u in (0:ℝ)..pulseEnd c z x, pulseRead c z x (b+1/10^12) u

theorem SaddleAt.pulse_read_cont (h : SaddleAt c z x) (hz : 0 < z) (b : ℝ) :
    Continuous (pulseRead c z x b) :=
  Complex.continuous_re.comp ((h.pulse_continuous hz b).comp
    (continuous_id.div_const (waveSD c z x)))

theorem SaddleAt.pulse_stretch (h : SaddleAt c z x) (hz : 0 < z) (b : ℝ) :
    2*(∫ u in (0:ℝ)..pulseEnd c z x, pulseRead c z x b u) =
      waveSD c z x*(∫ t in -π..π, pulseWave c z x b t).re := by
  have he (u : ℝ) : pulseRead c z x b (-u) = pulseRead c z x b u := by
    rw [pulseRead,pulseRead,neg_div,← h.pulse_reflect hz,Complex.conj_re]
  rw [← track_double (h.pulse_read_cont hz b) he]
  exact track_stretch (h.pulse_continuous hz b) (h.pulse_sd hz) π

theorem SaddleAt.pulse_area (h : SaddleAt c z x) (hz : 0 < z) (b : ℝ) :
    waveSD c z x*π*testAt c z x b = pulseMass c z x*pulseArea c z x b := by
  unfold testAt arcScan pulseArea
  simp_rw [h.pulse_value hz]
  rw [intervalIntegral.integral_const_mul,show (2:ℂ)*π=↑(2*π) by push_cast <;> rfl,
    Complex.div_ofReal_re,Complex.re_ofReal_mul]
  have hp := Real.pi_pos
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [mul_left_comm (2:ℝ) (pulseMass c z x),h.pulse_stretch hz]
  field_simp <;> ring

theorem SaddleAt.pulse_neg (h : SaddleAt c z x) (hz : 0 < z) (ht : testAt c z x b < 0) :
    pulseArea c z x b < 0 := by
  have hh := mul_neg_of_pos_of_neg (mul_pos (h.pulse_sd hz) Real.pi_pos) ht
  rw [h.pulse_area hz] at hh
  by_contra! ha
  exact hh.not_ge (mul_nonneg (pulse_positive c h.1.1 h.1.2 hz).le ha)

end Patterns.Weighted.AxisFlow
