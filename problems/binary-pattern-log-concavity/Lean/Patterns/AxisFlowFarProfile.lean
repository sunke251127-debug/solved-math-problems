import Patterns.AxisFlowFarVariance

/-!
# A uniform profile margin for the short case

The same variance comparison that is needed for
the two roots gives a profile of at least 1.43
and a radius scale above three hundred million.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarShort.profile_floor (h : FarShort P K c z x b) :
    143/100 ≤ Density.profile c.p x z := by
  obtain ⟨hx,hy⟩ := h.data.center.1
  have hg := Density.geom_pos hx hy
  obtain ⟨ha,hb⟩ := h.variances
  have hv := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10) (h.geometry.1.trans ha)
  have hh : phaseVar x ≤ (1+Density.geom x)^2 := by
    rw [phaseVar]
    linarith only [hg]
  have hs := pow_le_pow_left₀ (by positivity) h.speed_bounds.2.2 2
  change 143/100 ≤ speed c.p z x^2/Density.spread c.p x (Density.share c.p x z)
  rw [le_div_iff₀ hv]
  linarith only [hb,hh,hs,hv]

theorem FarShort.scale_floor (h : FarShort P K c z x b) :
    10^17 ≤ waveSD c z x^2 := by
  rw [h.data.center.total_spread h.data.weight]
  exact le_trans (by norm_num : (10:ℝ)^17 ≤ 1000000000000000000*(1/10))
    (mul_le_mul h.data.size (h.geometry.1.trans h.variances.1) (by norm_num) (slots_pos c).le)

theorem FarShort.ratio_sq (h : FarShort P K c z x b) :
    broadRatio c z x 164^2 ≤ 3/10^13 := by
  have hs := h.data.center.pulse_sd h.data.weight
  rw [broadRatio,div_pow,div_le_iff₀ (by positivity)]
  push_cast
  linarith only [h.scale_floor]

theorem FarShort.change_level (h : FarShort P K c z x b) (hd : 0 ≤ d) (hu : d ≤ 1) :
    BroadWindow c z x d 164 :=
  ⟨⟨h.data.small,h.data.large,h.data.lower,h.data.center,hd,hu,h.data.total,
    by linarith only [h.profile_floor,hu]⟩,h.band.lower,h.band.free,h.band.speed,h.band.scale⟩

end Patterns.Weighted.AxisFlow
