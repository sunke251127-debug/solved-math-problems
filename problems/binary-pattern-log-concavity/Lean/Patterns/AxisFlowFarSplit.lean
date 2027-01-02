import Patterns.AxisFlowFarResidual

/-!
# Removing a damped secondary root

A pointwise decomposition with a uniform bound
independent of the angle on the inner arc.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarBand.inner (h : FarBand c z x b)
    (hw : BroadWindow c z x b m) (ht : 0 ≤ t) (hp : |t| ≤ π)
    (hl : (m:ℝ)*t ≤ 1/20) (hq : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖pulseBranch c z x (b+1/10^12) t B A‖ ≤ farInside c z x ∧
      pulseGain c.p x z/2 ≤ ‖A-B‖ := by
  obtain ⟨hb,hd⟩ := hw.secondary ht hp hl hq
  have hk := h.data.large.trans (slot_range c).1
  have he : 0 ≤ Density.share c.p x z :=
    (Density.share_bounds (show 0 < c.p from c.hp) h.data.center.1.1 h.data.center.1.2
      h.data.weight).1.le
  have hh : ‖B^(slotsAt c-1)‖ ≤ farDecay ((slotsAt c:ℝ)*Density.share c.p x z) := by
    rw [norm_pow]
    exact far_power (by omega) he (norm_nonneg _) hb
  refine ⟨?_,hd⟩
  rw [norm_sub_rev] at hd
  exact (h.data.branch_rough hh hd (by linarith only [hb,he]) t).trans_eq
    (by unfold farInside; ring)

theorem FarBand.inner_split (h : FarBand c z x b)
    (hw : BroadWindow c z x b m) (hu : 0 ≤ u)
    (hh : u ≤ pulseEnd c z x) (hl : (m:ℝ)*(u/waveSD c z x) ≤ 1/20) :
    let t := u/waveSD c z x
    ∃ A B, PhasePair c.p x (Density.share c.p x z) t A B ∧ pulseGain c.p x z/2 ≤ ‖A-B‖ ∧
      |pulseRead c z x (b+1/10^12) u-(pulseBranch c z x (b+1/10^12) t A B).re| ≤ farInside c z x := by
  obtain ⟨hx,hy⟩ := h.data.center.1
  have hv := h.data.center.pulse_sd h.data.weight
  have ht := div_nonneg hu hv.le
  have hp : |u/waveSD c z x| ≤ π := by
    rw [abs_of_nonneg ht,div_le_iff₀ hv,mul_comm π]
    exact hh
  obtain ⟨A,B,hq⟩ := phase_roots c.p x (Density.share c.p x z) (u/waveSD c z x)
  obtain ⟨hb,hd⟩ := h.inner hw ht hp hl hq
  have hg := zero_lt_one.trans (pulse_gain (show 0 < c.p from c.hp) hx hy h.data.weight).1
  have hn := sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hg).trans_le hd))
  refine ⟨A,B,hq,hd,?_⟩
  rw [pulseRead,hq.pulse hn,Complex.add_re,add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans hb

end Patterns.Weighted.AxisFlow
