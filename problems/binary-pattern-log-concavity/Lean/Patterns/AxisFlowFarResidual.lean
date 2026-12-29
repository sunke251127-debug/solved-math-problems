import Patterns.AxisFlowFarLeading

/-!
# Two uniform errors for a bounded window

Keep separate errors for the exterior arc and the
second branch. Only the latter needs a large
product of the slot count and the monomer share.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

def farWaste (c : Center) (z x : ℝ) := farOutside c x+farInside c z x

theorem far_outside_pos (c : Center) (x : ℝ) : 0 ≤ farOutside c x := by
  unfold farOutside farDecay
  positivity

theorem far_inside_pos (c : Center) (z x : ℝ) : 0 ≤ farInside c z x := by
  unfold farInside farDecay
  positivity

theorem far_waste_pos (c : Center) (z x : ℝ) : 0 ≤ farWaste c z x :=
  add_nonneg (far_outside_pos c x) (far_inside_pos c z x)

theorem FarCandidate.waste (h : FarCandidate P K c z x b) (hm : m ≤ 164)
    (hw : BroadWindow c z x b m) (hs : 100000 ≤ (slotsAt c:ℝ)*Density.share c.p x z) :
    pulseEnd c z x*farWaste c z x ≤ (Density.profile c.p x z+1)/10^12 := by
  unfold farWaste
  linarith only [h.inner_cost hm hw hs,h.outer_cost hm hw]

theorem FarCandidate.outside_read (h : FarCandidate P K c z x b) (hm : m ≤ 164)
    (hu : 0 ≤ u) (hh : u ≤ pulseEnd c z x) (hl : 1/20 ≤ (m:ℝ)*(u/waveSD c z x)) :
    |pulseRead c z x (b+1/10^12) u| ≤ farOutside c x := by
  have hw := h.data.center.pulse_sd h.data.weight
  have ht : |u/waveSD c z x| ≤ π := by
    rw [abs_of_nonneg (div_nonneg hu hw.le),div_le_iff₀ hw,mul_comm π]
    exact hh
  obtain ⟨hx,hy⟩ := h.data.center.1
  have hk := h.data.large.trans (slot_range c).1
  have he := (frame_extra c).2.1
  have hv := wave_decay hy (arc_norm hx.le (u/waveSD c z x))
  have hp := far_cut_power (show 13 ≤ slotsAt c by omega)
    (show slotsAt c ≤ orderAt c+1 by omega) hx hy hm ht hl
  apply (Complex.abs_re_le_norm _).trans ((h.data.bound (u/waveSD c z x)).trans _)
  unfold farOutside
  exact mul_le_mul (by linarith only [slots_pos c]) hp (pow_nonneg hv.1.le _) (by positivity)

end Patterns.Weighted.AxisFlow
