import Patterns.AxisFlowPulseDamping

/-!
# A global bound that includes double roots

Combining the site powers with the remaining free
factors recovers exactly the order of the central
binomial coefficient. This gives a bound on the
entire outer arc without a root separation condition.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

theorem pulse_tile_norm (c : Center) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (hb : 0 ≤ b) (ht : b ≤ 2) (t : ℝ) :
    ‖pulseTile c z x b t‖ ≤ 4*(slotsAt c:ℝ)*(waveCut x t^(slotsAt c-1)*frameEdge c z x) := by
  obtain ⟨hw,hl⟩ := wave_decay hu (arc_norm hx.le t)
  have hd : 0 ≤ frameEdge c z x := zero_le_one.trans (pulse_edge c hx hu hz)
  have hr : (1:ℝ) ≤ slotsAt c := by exact_mod_cast (c.hk.trans (slot_range c).1)
  exact pulse_poly_norm (w:=waveCut x t) hw.le hl hd hr hb ht (phase_norm_one _)
    (fun i => pulse_value_norm c hx hu hz i t) _

theorem pulse_global (c : Center) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (hb : 0 ≤ b) (ht : b ≤ 2) (t : ℝ) :
    ‖pulseWave c z x b t‖ ≤ 8*(slotsAt c:ℝ)*waveCut x t^orderAt c := by
  obtain ⟨hg,hg'⟩ := pulse_gain (show 0 < c.p from c.hp) hx hu hz
  have he := zero_lt_one.trans_le (pulse_edge c hx hu hz)
  have hh := zero_lt_one.trans hg
  have hw : 0 < waveCut x t := (wave_decay hu (arc_norm hx.le t)).1
  rw [pulseWave,norm_mul]
  apply (mul_le_mul_of_nonneg_left (pulse_tile_norm c hx hu hz hb ht t) (norm_nonneg _)).trans
  rw [norm_mul,frame_clock_norm,mul_one,norm_mul,norm_pow,phase_free_norm hx hu,
    Complex.norm_of_nonneg (div_nonneg hh.le he.le),← (frame_extra c).2.1,pow_add]
  have hd := mul_le_mul_of_nonneg_right hg'.le
    (show 0 ≤ 4*(slotsAt c:ℝ)*waveCut x t^frameExtra c*waveCut x t^(slotsAt c-1) by positivity)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ he]
  linarith only [mul_le_mul_of_nonneg_right hd he.le]

end Patterns.Weighted.AxisFlow
