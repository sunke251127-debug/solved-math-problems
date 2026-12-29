import Patterns.AxisFlowFarLower

/-!
# Small total share for short words

A large total share forces a positive central
integral, contradicting the bound from the tail.
The remaining case has radius bounded away from zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarCandidate.arcBand (h : FarCandidate P K c z x b) : FarBand c z x b := by
  refine ⟨h.data,h.negative,h.space,h.margin,?_,far_cost (slots_pos c).le h.share_bounds.1⟩
  intro hl
  have hx := h.data.center.1.1
  linarith only [h.small_spread hl,mul_le_mul_of_nonneg_right h.space.2.1.le hx.le,hx]

theorem FarBand.sparse (h : FarBand c z x b) (hs : ¬LongWord c) :
    (slotsAt c:ℝ)*Density.share c.p x z < 100000 := by
  obtain ⟨m,hm,hw⟩ := h.window hs
  by_contra! ht
  have ha := h.lower_integral hm hw ht
  dsimp only at ha
  have hb := h.center_budget hm hw ht
  have hd := mul_le_mul_of_nonneg_left (h.ratio hm) (add_nonneg hw.height zero_le_one)
  linarith only [ha,hb,hd,h.margin,h.data.ceiling]

theorem FarCandidate.short_small_share (h : FarCandidate P K c z x b)
    (hs : ¬LongWord c) :
    (slotsAt c:ℝ)*Density.share c.p x z < 100000 ∧ 1/10 < x := by
  have he := h.arcBand.sparse hs
  exact ⟨he,h.radius he.le⟩

theorem FarCandidate.short_needed (h : FarCandidate P K c z x b)
    (hs : ¬LongWord c) :
    1/10 < x ∧ Density.share c.p x z ≤ 1/10^13 ∧ (slotsAt c:ℝ) ≤ 10^63 := by
  obtain ⟨ha,hx⟩ := h.short_small_share hs
  have he : 0 ≤ Density.share c.p x z := by linarith only [h.share_bounds.1]
  exact ⟨hx,by linarith only [ha,mul_le_mul_of_nonneg_right h.data.size he],
    by linarith only [ha,mul_le_mul_of_nonneg_left h.share_bounds.1 (slots_pos c).le]⟩

theorem far_reduction (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ (c : Center) (z x b : ℝ), FarCandidate P K c z x b ∧
      (remoteLong P K c z ∨ (¬LongWord c ∧ (slotsAt c:ℝ)*Density.share c.p x z < 100000 ∧
        1/10 < x ∧ Density.share c.p x z ≤ 1/10^13 ∧ (slotsAt c:ℝ) ≤ 10^63)) := by
  obtain ⟨c,z,x,b,h⟩ := far_needed hp hk hn
  refine ⟨c,z,x,b,h,?_⟩
  by_cases hl : LongWord c
  · exact Or.inl (h.long hl)
  exact Or.inr ⟨hl,(h.short_small_share hl).1,h.short_needed hl⟩

end Patterns.Weighted.AxisFlow
