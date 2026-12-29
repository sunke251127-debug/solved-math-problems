import Patterns.AxisFlowWaveDamping
import Patterns.AxisFlowWaveRates

/-!
# Damping the integer shift and the geometric mark

The same attenuation pays for the loss in either
direction. The estimate does not use a lower
bound on the radius.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem wave_delta_norm (hx : 0 < x) (hu : x < 1) (hn : ‖X‖ = x) :
    ‖waveDelta x X‖ ≤ 2*Density.geom x := by
  have hh : ‖waveG X‖ ≤ Density.geom x := by
    rw [waveG,norm_div,hn,Density.geom]
    exact div_le_div_of_nonneg_left hx.le (sub_pos.mpr hu) (wave_dist hn)
  unfold waveDelta
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_of_nonneg (Density.geom_pos hx hu).le]
  linarith only [hh]

theorem SaddlePoint.shift_bound (h : SaddlePoint c z x) (hr : h.range)
    (d : ArcSide) (hn : ‖X‖ = x) :
    waveDecay x X*‖waveShift d c z x X‖ ≤ 18*(slotsAt c:ℝ) := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  have ht : |d.orient| = 1 := by cases d <;> simp [ArcSide.orient]
  have hw := (wave_decay hu hn).1
  have hv := wave_phase_bound d hx hu hn
  have hh : waveDecay x X*‖d.phase x X-1‖*slopeMove c.p x (Density.share c.p x z) ≤ 18 := by
    linarith only [hv,mul_le_mul_of_nonneg_left (h.beta_bound hr)
      (show 0 ≤ waveDecay x X*‖d.phase x X-1‖ by positivity)]
  rw [waveShift,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,ht,one_mul,
    abs_of_pos h.move,abs_of_pos (slots_pos c)]
  linarith only [mul_le_mul_of_nonneg_left hh (slots_pos c).le]

theorem SaddlePoint.free_bound (h : SaddlePoint c z x) (hr : h.range)
    (s : ℕ) (hn : ‖X‖ = x) :
    ‖(saddleTilt c.p x:ℂ)*((s:ℂ)+1)*waveDelta x X‖ ≤ 10*((s:ℝ)+1) := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  have hg : Density.geom x ≤ (c.p:ℝ) := by linarith only [h.geom_bound hr]
  have hd : |saddleTilt c.p x| * ‖waveDelta x X‖ ≤ 10 := by
    linarith only [h.tilt_bound hr,
      mul_le_mul_of_nonneg_left hg (abs_nonneg (saddleTilt c.p x)),
      mul_le_mul_of_nonneg_left (wave_delta_norm hx hu hn) (abs_nonneg (saddleTilt c.p x))]
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,← Nat.cast_add_one,
    Complex.norm_natCast,Nat.cast_add_one]
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ (s:ℝ)+1 by positivity)]

end Patterns.Weighted.AxisFlow
