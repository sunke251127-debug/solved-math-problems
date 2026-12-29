import Patterns.AxisFlowTinyExclude

/-!
# A scale for the remaining compact radii

Choose an integer at least as large as both the width
and the mean length of a free step. The Gaussian
scale is much larger. The two descriptions separate
facts about the central interval from the conditions
needed on the rest of the semicircle.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

structure BroadWindow (c : Center) (z x b : ℝ) (m : ℕ) : Prop where
  data : PulseData c z x b
  lower : 54 ≤ m
  free : 1+Density.geom x ≤ (m:ℝ)
  speed : (m:ℝ) ≤ 54*AxisPressure.speed c.p z x
  scale : 1000000*(m:ℝ)^2 ≤ 3*waveSD c z x^2

structure CompactBand (c : Center) (z x : ℝ) (m : ℕ) : Prop where
  scan : CompactScan c z x
  lower : 54 ≤ m
  upper : m ≤ 164
  free : 1+Density.geom x ≤ (m:ℝ)
  speed : (m:ℝ) ≤ 54*AxisPressure.speed c.p z x
  variance : (m:ℝ)^2 ≤ 3000000000000*phaseVar x

theorem CompactScan.band (h : CompactScan c z x) :
    ∃ m : ℕ, CompactBand c z x m := by
  have hm := h.data.speed_lower
  have hx := h.center.1.1
  have hh := h.center.1.2
  have hg := Density.geom_pos hx hh
  by_cases hl : 1+Density.geom x ≤ 54
  · have hv : x ≤ phaseVar x := by
      have ha : x ≤ Density.geom x := by
        rw [Density.geom,le_div_iff₀ (sub_pos.mpr hh)]
        linarith only [sq_nonneg x]
      rw [phaseVar]
      linarith only [ha,sq_nonneg (Density.geom x)]
    refine ⟨54,h,le_rfl,by decide,?_,?_,?_⟩ <;> push_cast
    · exact hl
    · linarith only [hm]
    linarith only [hv,h.radius_floor]
  have hb := speed_lower (show 0 < c.p from c.hp) hx hh h.data.weight
  have hs : 0 ≤ initialSpeed c.p := by unfold initialSpeed; split <;> norm_num
  have ht := h.center.geom_le h.data.weight h.short
  refine ⟨164,h,by decide,le_rfl,?_,?_,?_⟩ <;> push_cast
  · linarith only [ht]
  · linarith! only [hl,hb,hs]
  rw [phaseVar]
  linarith only [hl,sq_nonneg (Density.geom x)]

end Patterns.Weighted.AxisFlow
