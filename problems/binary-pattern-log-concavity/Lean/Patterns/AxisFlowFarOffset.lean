import Patterns.AxisFlowFarSecant

/-!
# Applying the share bound to the exponent

The first odd index can exceed the slot count
by one. Reserve enough room to accommodate that
difference and the exponent r − 1.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_rate_floor (hp : 18 ≤ a) (hu : a ≤ 54) (he : 0 ≤ e) (hf : e ≤ 1/10^13)
    (hv : 40 ≤ v) (hs : a-3/25 ≤ 2*a*w*e) (hw : v*w=M+1) :
    v-v/(8*a) ≤ 2*(M-2)*e := by
  have ha : 0 < a := by linarith only [hp]
  have hh : 0 ≤ v := by linarith only [hv]
  have ht := mul_le_mul_of_nonneg_left hs hh
  have hx : 8*a*(v/(8*a))=v := mul_div_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ ha
  linarith only [ht,hx,hv,mul_le_mul hu hf he (by norm_num),
    congrArg (fun y => 2*a*y*e) hw]

theorem FarCandidate.offset (h : FarCandidate P K c z x b) (hs : ¬LongWord c) :
    let v := farRate P K z
    let e := Density.share c.p x z
    v-v/(8*(P:ℝ)) ≤ 2*((firstOddAtLeast K:ℝ)-2)*e ∧ 1 ≤ (firstOddAtLeast K:ℝ)*e := by
  have hp : (18:ℝ) ≤ P := by exact_mod_cast h.region.1
  have hu : (P:ℝ) ≤ 54 := by exact_mod_cast h.fits.1.trans h.data.small
  have he : 0 ≤ Density.share c.p x z := by linarith only [h.share_bounds.1]
  have ht : 0 < z/(P:ℝ)^2 := by linarith only [h.region.2.2.1]
  have hr := far_rate_floor hp hu he (h.short_needed hs).2.1 h.rate (h.share_floor hs)
    (show farRate P K z*Real.sqrt (z/(P:ℝ)^2)=(firstOddAtLeast K:ℝ)+1 from
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr ht).ne')
  have hq := (far_offset hp h.load_data.1 h.rate h.load_data.2.2).2.1
  exact ⟨hr,by linarith only [hq,hr,h.rate,he]⟩

end Patterns.Weighted.AxisFlow
