import Patterns.AxisFlowBroadSecondary

/-!
# A uniform bound for the secondary contribution

On the inner arc the separation of the roots gives
the branch formula. The same integrable constant now
bounds the outer arc and the omitted inner branch.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem CompactBand.inner (h : CompactBand c z x m) (ht : 0 ≤ t) (hp : |t| ≤ π)
    (hl : (m:ℝ)*t ≤ 1/20) (hq : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖pulseBranch c z x (1+1/10^12) t B A‖ ≤ broadWaste c ∧
      pulseGain c.p x z/2 ≤ ‖A-B‖ := by
  obtain ⟨hb,hd⟩ := h.window.secondary ht hp hl hq
  have he := h.scan.broad_share
  have hn : ‖B‖ ≤ 1-1/7000000000000000 := by linarith only [hb,he]
  have hk := h.scan.large.trans (slot_range c).1
  have hh : ‖B^(slotsAt c-1)‖ ≤ broadDecay (slotsAt c) := by
    rw [norm_pow]
    exact broad_exponent (by omega) (norm_nonneg _) hn
  refine ⟨?_,hd⟩
  rw [norm_sub_rev] at hd
  exact (h.scan.data.branch_rough hh hd (by linarith only [hn]) t).trans_eq
    (by unfold broadWaste; ring)

theorem CompactBand.inner_split (h : CompactBand c z x m) (hu : 0 ≤ u)
    (hh : u ≤ pulseEnd c z x) (hl : (m:ℝ)*(u/waveSD c z x) ≤ 1/20) :
    let t := u/waveSD c z x
    ∃ A B, PhasePair c.p x (Density.share c.p x z) t A B ∧ pulseGain c.p x z/2 ≤ ‖A-B‖ ∧
      |pulseRead c z x (1+1/10^12) u-(pulseBranch c z x (1+1/10^12) t A B).re| ≤ broadWaste c := by
  obtain ⟨hx,hy⟩ := h.scan.center.1
  have hw := h.scan.center.pulse_sd h.scan.data.weight
  have ht := div_nonneg hu hw.le
  have hp : |u/waveSD c z x| ≤ π := by
    rw [abs_of_nonneg ht,div_le_iff₀ hw,mul_comm π]
    exact hh
  obtain ⟨A,B,hq⟩ := phase_roots c.p x (Density.share c.p x z) (u/waveSD c z x)
  obtain ⟨hb,hd⟩ := h.inner ht hp hl hq
  have hg := zero_lt_one.trans (pulse_gain (show 0 < c.p from c.hp) hx hy h.scan.data.weight).1
  have hn := sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hg).trans_le hd))
  refine ⟨A,B,hq,hd,?_⟩
  rw [pulseRead,hq.pulse hn,Complex.add_re,add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans hb

end Patterns.Weighted.AxisFlow
