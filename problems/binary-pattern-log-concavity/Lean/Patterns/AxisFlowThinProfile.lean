import Patterns.AxisFlowThinMargin

/-!
# An absolute bound on the pressure profile at a large score

Apply the odd loss test first, with no assumed
lower bound on the share. The resulting bound
excludes the interval up to one quarter and
opens the sharper Gaussian test.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.thin_profile (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) : Density.profile c.p x z < 6/5 := by
  by_contra! hg
  obtain ⟨w,hw⟩ := h.thin_choice hr hk
  have hh := h.thin_cap hr hw .before
  obtain ⟨hm,hc⟩ := h.thin_approx hr hk .before
  have hs := hk.trans (slot_range c).1
  have hn : (1000:ℝ) ≤ slotsAt c := by exact_mod_cast (show 1000 ≤ slotsAt c by omega)
  have hy := thin_pos (slotsAt c) (Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight).1
  have hl := lt_of_lt_of_le (by norm_num : (0:ℝ)<5/12) (thin_mass_floor h.height_range.1)
  exact hh.not_gt (thin_diagonal hn hg hy.le hw.1 hw.2.1 hw.2.2.2 hl hm hc)

theorem SaddlePoint.thin_exclude (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) : 1/4 < Density.share c.p x z := by
  by_contra! he
  linarith only [h.thin_low hr he,h.thin_profile hr hk]

theorem SaddlePoint.large_share (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) : 41/100 < Density.share c.p x z :=
  h.bell_exclude hr hk (h.thin_exclude hr hk).le

theorem thin_wide {P K : ℕ} (hp : 55 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ ∃ z x, ∃ h : SaddlePoint c z x, h.range ∧ h.exception ∧
      41/100 < Density.share c.p x z ∧ Density.profile c.p x z < 10073/10000 ∧
      (h.score < 944/1000 → Density.profile c.p x z < 9514/10000) := by
  obtain ⟨c,hc,z,x,h,hr,hu⟩ := saddle_wide hp (by omega) hn
  have hs := hk.trans hc.2
  have he := (h.thin_exclude hr hs).le
  exact ⟨c,hc,z,x,h,hr,hu,h.large_share hr hs,h.bell_flat hr hs he,h.bell_after hr hs he⟩

end Patterns.Weighted.AxisFlow
