import Patterns.AxisFlowTinyNorm

/-!
# A pointwise estimate for the principal contribution

The error is chosen for integration. A thousandth of
the height is left available for the second root.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_charge (hh : 0 ≤ H) (hu : 0 ≤ u) (hs : 34*t ≤ u) :
    H*bellWeight u*
        (101/100*tinyCost u+(201/100*t+1/10000)*u^2+(u/68+1/1000)*u^4) ≤
      H*(tinyError u-1/1000) := by
  have hw : 0 ≤ bellWeight u := (Real.exp_pos _).le
  have hl : bellWeight u ≤ 1 := by
    rw [bellWeight,Real.exp_le_one_iff]
    linarith only [sq_nonneg u]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh
  unfold tinyError
  linarith only [hl,mul_le_mul_of_nonneg_left (tiny_polynomial hu hs) hw]

theorem CompactScan.tiny_leading (h : CompactScan c z x) (hx : x ≤ 1/1000000000)
    (hu : 0 ≤ u) (hl : u ≤ 8)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B)
    (ha : ‖A-1‖ ≤ 2*(u^2/(slotsAt c:ℝ))/3) (hd : pulseGain c.p x z/2 ≤ ‖A-B‖) :
    ‖pulseBranch c z x (1+1/10^12) (u/waveSD c z x) A B-
      ↑(Density.profile c.p x z*(u^2*bellModel u):ℝ)‖ ≤
        Density.profile c.p x z*(tinyError u-1/1000) := by
  obtain ⟨ht,hs,_,_⟩ := h.data.central_scale hu (by linarith only [hl])
  obtain ⟨h₁,h₂⟩ := h.center.1
  have hw := wave_decay h₂ (arc_norm h₁.le (u/waveSD c z x))
  have hn := (hq.cut (show 0 < c.p from c.hp) h₁ h₂ h.data.weight).1.trans hw.2
  have hh := zero_le_one.trans h.height
  obtain ⟨hp,hr⟩ := h.tiny_window hx hu hl hq ha
  obtain ⟨hm,hb⟩ := h.tiny_envelope hx hu hl hq ha hd
  have hk := h.tiny_kernel hx hu hl hn ha
  rw [tiny_factor]
  exact (tiny_norm hh hu ((bell_weight u).1.trans_le (bell_weight u).2).le ht
    hp hr hm hb hk).trans (tiny_charge hh hu hs)

end Patterns.Weighted.AxisFlow
