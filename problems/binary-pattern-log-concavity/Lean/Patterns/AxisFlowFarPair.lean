import Patterns.AxisFlowFarExterior

/-!
# The two signed readings on the inner arc

Use a single pair of roots for both endpoint
levels and the signed level. The roots do not
depend on the comparison being made.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarShort.split (h : FarShort P K c z x b) (hu : 0 ≤ u)
    (hh : u ≤ pulseEnd c z x) (hl : 164*(u/waveSD c z x) ≤ 1/20) :
    let t := u/waveSD c z x
    let d := farLevel P K z+1/10^12
    ∃ A B, PhasePair c.p x (Density.share c.p x z) t A B ∧ pulseGain c.p x z/2 ≤ ‖A-B‖ ∧
      pulseRead c z x d u = (pulseBranch c z x d t A B).re+(pulseBranch c z x d t B A).re := by
  obtain ⟨hx,hy⟩ := h.data.center.1
  have hw := h.data.center.pulse_sd h.data.weight
  have ht := div_nonneg hu hw.le
  have hp : |u/waveSD c z x| ≤ π := by
    rw [abs_of_nonneg ht,div_le_iff₀ hw,mul_comm π]
    exact hh
  obtain ⟨A,B,hq⟩ := phase_roots c.p x (Density.share c.p x z) (u/waveSD c z x)
  have hd := (h.band.secondary ht hp (by push_cast; exact hl) hq).2
  have hg := zero_lt_one.trans (pulse_gain (show 0 < c.p from c.hp) hx hy h.data.weight).1
  have hn := sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hg).trans_le hd))
  refine ⟨A,B,hq,hd,?_⟩
  rw [pulseRead,hq.pulse hn,Complex.add_re]

theorem FarShort.main_read (h : FarShort P K c z x b)
    (hu : 0 ≤ u) (hl : 164*(u/waveSD c z x) ≤ 1/20)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B)
    (hd : pulseGain c.p x z/2 ≤ ‖A-B‖) :
    |(pulseBranch c z x (farLevel P K z+1/10^12) (u/waveSD c z x) A B).re| ≤
      5*((Density.profile c.p x z+1)*broadTail u) := by
  have hm : (↑(164:ℕ):ℝ)*(u/waveSD c z x) ≤ 1/20 := by push_cast; exact hl
  exact far_affine h.level.1 h.level.2.1 (far_branch_affine _ _ _ _ _ _ _)
    ((Complex.abs_re_le_norm _).trans ((h.change_level le_rfl zero_le_one).leading hu hm hq hd))
    ((Complex.abs_re_le_norm _).trans ((h.change_level zero_le_one le_rfl).leading hu hm hq hd))

end Patterns.Weighted.AxisFlow
