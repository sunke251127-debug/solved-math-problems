import Patterns.AxisFlowFarExponential

/-!
# Speed bounds in the small-share case

For a short candidate the geometric contribution
controls the speed from above and below. Use the
same window of width 164 throughout this case.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

structure FarShort (P K : ℕ) (c : Center) (z x b : ℝ) : Prop extends FarCandidate P K c z x b where
  short : ¬LongWord c

theorem FarShort.tiny (h : FarShort P K c z x b) :
    Density.share c.p x z ≤ 1/10^13 :=
  (h.short_needed h.short).2.1

theorem FarShort.speed_bounds (h : FarShort P K c z x b) :
    1+Density.geom x ≤ 164 ∧ 9 ≤ speed c.p z x ∧
      1199/1000*(1+Density.geom x) ≤ speed c.p z x := by
  obtain ⟨hx,hy⟩ := h.data.center.1
  have hp : 0 < c.p := c.hp
  have hl : (18:ℝ) ≤ c.p := by exact_mod_cast h.width
  have hu : (c.p:ℝ) ≤ 54 := by exact_mod_cast h.data.small
  have he := (Density.share_bounds hp hx hy h.data.weight).1
  have hv := (abs_le.mp (broad_loss hp hx hy h.data.small)).2
  have hm : Density.share c.p x z*saddleLoss c.p x ≤ 1/10^11 := by
    have hd : saddleLoss c.p x ≤ 27 := by push_cast at hv; linarith only [hv]
    linarith only [mul_le_mul_of_nonneg_left hd he.le,h.tiny]
  have hf : speed c.p z x = (c.p:ℝ)/2+1+Density.geom x-
      Density.share c.p x z*saddleLoss c.p x := saddle_speed _ _ _
  have hs := h.arcBand.speed_le h.short
  refine ⟨?_,?_,?_⟩ <;> linarith only [hf,hs,hm,hl,hu,Density.geom_pos hx hy]

theorem FarShort.band (h : FarShort P K c z x b) : BroadWindow c z x b 164 := by
  obtain ⟨hf,hs,_⟩ := h.speed_bounds
  refine ⟨h.data,by decide,?_,?_,?_⟩ <;> push_cast
  · exact hf
  · linarith only [hs]
  linarith only [h.space.2.2]

end Patterns.Weighted.AxisFlow
