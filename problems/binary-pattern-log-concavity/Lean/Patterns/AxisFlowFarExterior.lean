import Patterns.AxisFlowFarAffine

/-!
# The exterior arc at the signed level

The original wave admits a uniform estimate
without separating its roots on the exterior arc.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarShort.outside_level (h : FarShort P K c z x b) (hd : 0 ≤ d) (hf : d ≤ 1)
    (hu : 0 ≤ u) (hh : u ≤ pulseEnd c z x) (hl : 1/20 ≤ 164*(u/waveSD c z x)) :
    |pulseRead c z x (d+1/10^12) u| ≤ farOutside c x := by
  have hw := h.data.center.pulse_sd h.data.weight
  have ht : |u/waveSD c z x| ≤ π := by
    rw [abs_of_nonneg (div_nonneg hu hw.le),div_le_iff₀ hw,mul_comm π]
    exact hh
  obtain ⟨hx,hy⟩ := h.data.center.1
  have hk := h.data.large.trans (slot_range c).1
  have he := (frame_extra c).2.1
  have hv := wave_decay hy (arc_norm hx.le (u/waveSD c z x))
  have hp := far_cut_power (show 13 ≤ slotsAt c by omega)
    (show slotsAt c ≤ orderAt c+1 by omega) hx hy (le_refl 164) ht (by push_cast; exact hl)
  have hm := (h.change_level hd hf).data.bound (u/waveSD c z x)
  apply (Complex.abs_re_le_norm _).trans (hm.trans _)
  unfold farOutside
  exact mul_le_mul (by linarith only [slots_pos c]) hp (pow_nonneg hv.1.le _) (by positivity)

theorem FarShort.signed_outside (h : FarShort P K c z x b)
    (hu : 0 ≤ u) (hh : u ≤ pulseEnd c z x) (hl : 1/20 ≤ 164*(u/waveSD c z x)) :
    |pulseRead c z x (farLevel P K z+1/10^12) u| ≤ 5*farOutside c x :=
  far_affine h.level.1 h.level.2.1 (far_read_affine _ _ _ _ _)
    (h.outside_level le_rfl zero_le_one hu hh hl)
    (h.outside_level zero_le_one le_rfl hu hh hl)

end Patterns.Weighted.AxisFlow
