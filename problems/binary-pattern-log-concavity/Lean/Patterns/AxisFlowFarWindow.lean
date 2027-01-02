import Patterns.AxisFlowFarCandidate

/-!
# The short-word scale in the high-weight range

Below the long-word threshold, the speed is at most
three times the actual width plus a small additive
allowance. The spacing estimate ensures that the
inner expansion covers the first forty units.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

def farDecay (a : ℝ) := Real.exp (-(a/200))

/-- Data used by the semicircle comparison. The parameters are
the actual center and its test level, with no cutoff condition. -/
structure FarBand (c : Center) (z x b : ℝ) : Prop where
  data : PulseData c z x b
  negative : pulseArea c z x b < 0
  space : spaced c z x 10000000000000 3000000000000
  margin : b+1/60 < Density.profile c.p x z
  small_spread : x ≤ 1/1000000000 →
    Density.spread c.p x (Density.share c.p x z) ≤ 10^20*((slotsAt c:ℝ)*x)*x
  cost : 100000 ≤ (slotsAt c:ℝ)*Density.share c.p x z →
    48*(slotsAt c:ℝ)^2*farDecay ((slotsAt c:ℝ)*Density.share c.p x z) ≤ 1/10^12

theorem FarBand.speed_le (h : FarBand c z x b) (hs : ¬LongWord c) :
    speed c.p z x ≤ 3*(c.p:ℝ)+1/1000000 := by
  have hu : usable c+1 ≤ (3*slotsAt c+4)*c.p := Nat.succ_le_of_lt (lt_of_not_ge hs)
  have hh : (usable c:ℝ)+1 ≤ (3*(slotsAt c:ℝ)+4)*c.p := by exact_mod_cast hu
  have hm : (c.p:ℝ) ≤ 54 := by exact_mod_cast h.data.small
  apply le_of_mul_le_mul_right _ (slots_pos c)
  rw [h.data.center.balance]
  linarith only [hh,hm,h.data.size]

theorem FarBand.window (h : FarBand c z x b) (hs : ¬LongWord c) :
    ∃ m : ℕ, m ≤ 164 ∧ BroadWindow c z x b m := by
  have hh := h.data.speed_lower
  have hv := h.space.2.2
  by_cases hl : 1+Density.geom x ≤ 54
  · refine ⟨54,by decide,h.data,le_rfl,?_,?_,?_⟩ <;> push_cast
    · exact hl
    · linarith only [hh]
    linarith only [hv]
  have ht := speed_lower (p:=c.p) (show 0 < c.p from c.hp) h.data.center.1.1 h.data.center.1.2 h.data.weight
  have hn : 0 ≤ initialSpeed c.p := by unfold initialSpeed; split <;> norm_num
  have hm : (c.p:ℝ) ≤ 54 := by exact_mod_cast h.data.small
  refine ⟨164,le_rfl,h.data,by decide,?_,?_,?_⟩ <;> push_cast
  · linarith only [ht,hn,h.speed_le hs,hm]
  · linarith only [ht,hl,hn]
  linarith only [hv]

theorem FarBand.ratio (h : FarBand c z x b) (hm : m ≤ 164) :
    broadRatio c z x m^2 ≤ 1/100000000 := by
  have hv := h.data.center.pulse_sd h.data.weight
  have hl : (m:ℝ) ≤ 164 := by exact_mod_cast hm
  rw [broadRatio,div_pow,div_le_iff₀ (by positivity)]
  linarith only [h.space.2.2,pow_le_pow_left₀ (Nat.cast_nonneg m) hl 2]

theorem FarBand.angle (h : FarBand c z x b) (hm : m ≤ 164)
    (hu : 0 ≤ u) (hl : u ≤ 40) : (m:ℝ)*(u/waveSD c z x) ≤ 1/20 := by
  have hs : broadRatio c z x m ≤ 1/10000 := by
    by_contra! hh
    have hp : 0 < broadRatio c z x m := by linarith only [hh]
    linarith only [h.ratio hm,mul_lt_mul_of_pos_right hh hp,hh]
  rw [show (m:ℝ)*(u/waveSD c z x)=broadRatio c z x m*u by unfold broadRatio; ring]
  linarith only [mul_le_mul_of_nonneg_right hs hu,hl]

end Patterns.Weighted.AxisFlow
