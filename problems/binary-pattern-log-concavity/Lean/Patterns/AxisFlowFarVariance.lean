import Patterns.AxisFlowFarSpeed

/-!
# Comparing the exact and geometric variances

A monomer share bounded by ten to the minus
thirteen makes the relative variance error less
than four parts in a hundred million.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarShort.geometry (h : FarShort P K c z x b) :
    1/10 ≤ phaseVar x ∧ phaseVar x ≤ 164^2 := by
  obtain ⟨hx,hy⟩ := h.data.center.1
  have he := (h.short_needed h.short).1
  have hg : x ≤ Density.geom x := by
    rw [Density.geom,le_div_iff₀ (sub_pos.mpr hy)]
    linarith only [sq_nonneg x]
  refine ⟨?_,?_⟩
  · rw [phaseVar]
    linarith only [he,hg,sq_nonneg (Density.geom x)]
  have hh := broad_free hx hy h.band.free
  push_cast at hh
  exact hh

theorem FarShort.variances (h : FarShort P K c z x b) :
    let V := Density.spread c.p x (Density.share c.p x z)
    phaseVar x ≤ V ∧ V-phaseVar x ≤ 4/10^8*V := by
  obtain ⟨hx,hy⟩ := h.data.center.1
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hy h.data.weight
  have hj := Density.variance_nonneg hp hx hy
  have ht := mul_le_mul h.tiny ((tiny_variance hp hx hy).trans h.geometry.2) hj (by norm_num)
  have hh := pow_le_pow_left₀ (abs_nonneg _) (broad_loss hp hx hy h.data.small) 2
  rw [sq_abs,Nat.cast_ofNat] at hh
  have ha := mul_nonneg he.le (sub_nonneg.mpr (show Density.share c.p x z^2 ≤ 1 from pow_le_one₀ he.le hf.le))
  have hb : Density.share c.p x z*(1-Density.share c.p x z^2) ≤ 1/10^13 := by
    linarith only [h.tiny,pow_nonneg he.le 3]
  have hc := mul_le_mul hb hh (sq_nonneg _) (by norm_num)
  have hd : phaseVar x ≤ Density.spread c.p x (Density.share c.p x z) := by
    rw [saddle_spread,fixedSpread,phaseVar]
    exact (le_add_of_nonneg_right (mul_nonneg he.le hj)).trans
      (le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _)))
  refine ⟨hd,?_⟩
  change Density.spread c.p x (Density.share c.p x z)-phaseVar x ≤ _
  have hl := h.geometry.1.trans hd
  rw [saddle_spread,fixedSpread] at hl
  rw [saddle_spread,fixedSpread,phaseVar]
  linarith only [ht,hc,hl]

end Patterns.Weighted.AxisFlow
