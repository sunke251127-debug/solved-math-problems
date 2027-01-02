import Patterns.AxisFlowPhaseWindow

/-!
# Damping of the second root in the central region

When the ordinary fraction is at least a quarter,
the second root has modulus at most four fifths
in the moving frame. The original separation is
at least half the positive root at the saddle.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

theorem SaddlePoint.close (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (ht : |waveSD c z x*t| ≤ 10) (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖A-1‖ ≤ 1/4 ∧ 3/4 ≤ ‖A‖ := by
  have hr : (278:ℝ) ≤ slotsAt c := by exact_mod_cast hk.trans (slot_range c).1
  have ha := (h.central_pair hk ht hh).1
  have hv := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hv
  have hl : ‖A-1‖ ≤ 1/4 := by
    apply ha.trans
    rw [div_le_iff₀ (mul_pos (by norm_num) (slots_pos c))]
    linarith only [hr,hv]
  have hu := norm_sub_norm_le (1:ℂ) A
  rw [norm_one,norm_sub_rev] at hu
  exact ⟨hl,by linarith only [hu,hl]⟩

theorem SaddlePoint.companion (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (he : 1/4 ≤ Density.share c.p x z) (ht : |waveSD c z x*t| ≤ 10)
    (hh : PhasePair c.p x (Density.share c.p x z) t A B) : ‖B‖ ≤ 4/5 := by
  obtain ⟨hu,hv⟩ := Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  have hb := phase_constant_le h.center.1.1 h.center.1.2 hu hv c.p t
  rw [hh.const,norm_neg,norm_mul] at hb
  have hw : waveRatio (Density.share c.p x z) ≤ 3/5 := by
    rw [waveRatio,div_le_iff₀ (by positivity)]
    linarith only [he]
  linarith only [hb,hw,mul_le_mul_of_nonneg_right (h.close hk ht hh).2 (norm_nonneg B)]

def phaseNative (p : ℕ) (x z t : ℝ) (A : ℂ) := A/phaseScale p x z t

theorem SaddlePoint.separated (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (ht : |waveSD c z x*t| ≤ 10) (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    Density.root c.p z x/2 ≤ ‖phaseNative c.p x z t A-phaseNative c.p x z t B‖ := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  have hd := (h.central_pair hk ht hh).2.2
  have hr := wave_root_pos (show 0 < c.p from c.hp) hx hu h.weight
  rw [phaseNative,phaseNative,← sub_div,norm_div,
    le_div_iff₀ (norm_pos_iff.mpr (phase_scale_ne (show 0 < c.p from c.hp) hx hu h.weight t)),
    phase_scale_norm (show 0 < c.p from c.hp) hx hu h.weight,show Density.root c.p z x/2*
      (waveCut x t/Density.root c.p z x) = waveCut x t/2 by field_simp]
  have hw : waveCut x t ≤ 1 := (wave_decay hu (arc_norm hx.le t)).2
  linarith only [hd,hw]

end Patterns.Weighted.AxisFlow
