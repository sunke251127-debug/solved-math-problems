import Patterns.AxisFlowSecondError

/-!
# One branch for the nine central integrands

Only the leading root power must be evaluated
when the ordinary fraction is at least a quarter.
The remaining parameters keep the two-root formula.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

def phaseLeading (w : WavePart) (m : WaveMode) (d : ArcSide) (c : Center)
    (z x t : ℝ) (A B : ℂ) :=
  let U := phaseNative c.p x z t A
  let V := phaseNative c.p x z t B
  w.contribution m d c z x (arcPoint x t) (U-V) U/(U-V)

theorem SaddlePoint.physical_ne (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (ht : |waveSD c z x*t| ≤ 10) (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    phaseNative c.p x z t A ≠ phaseNative c.p x z t B :=
  sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le
    (half_pos (wave_root_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight)) (h.separated hk ht hh)))

theorem second_ratio (A B X Y : ℂ) :
    (X-Y)/(A-B) = X/(A-B)+Y/(B-A) := by
  rw [sub_div,← neg_sub A B,div_neg,← sub_eq_add_neg]

theorem SaddlePoint.two_phases (h : SaddlePoint c z x) (hk : 278 ≤ c.k)
    (ht : |waveSD c z x*t| ≤ 10) (hh : PhasePair c.p x (Density.share c.p x z) t A B)
    (d : ArcSide) (w : WavePart) (m : WaveMode) :
    w.integrand m (h.panel d) c z (arcPoint x t) =
      phaseLeading w m d c z x t A B+phaseLeading w m d c z x t B A := by
  obtain ⟨hs,hz⟩ := hh.physical (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  rw [h.factored d hs hz (h.physical_ne hk ht hh)]
  exact second_ratio _ _ _ _

theorem SaddlePoint.one_phase (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (ht : |waveSD c z x*t| ≤ 10)
    (hh : PhasePair c.p x (Density.share c.p x z) t A B)
    (d : ArcSide) (w : WavePart) (m : WaveMode) :
    ‖w.integrand m (h.panel d) c z (arcPoint x t)-phaseLeading w m d c z x t A B‖ ≤
      waveMass c z x c.k/10^16 := by
  have hn := h.physical_ne hr.2.1 ht hh
  rw [h.two_phases hr.2.1 ht hh,add_sub_cancel_left]
  change ‖w.contribution m d c z x _ _ _ /
    (phaseNative c.p x z t B-phaseNative c.p x z t A)‖ ≤ _
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))]
  exact h.companion_bound hr d m w he ht hh

end Patterns.Weighted.AxisFlow
