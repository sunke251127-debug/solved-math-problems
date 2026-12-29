import Patterns.AxisFlowFarCosine

/-!
# A sharp use of the product of the roots

The constant coefficient records both copies
of the geometric contribution. A lower bound for
the first root transfers this decay to the second.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_product (hx : 0 < x) (hu : x < 1) (he : 0 < e) (hf : e < 1)
    (hq : PhasePair p x e t A B) :
    ‖A‖*‖B‖ = waveRatio e*waveCut x t^2 := by
  rw [← norm_mul,← norm_neg (A*B),← hq.const,phaseConstant,phaseTwo,phaseDrift,
    norm_mul,Complex.norm_of_nonneg (wave_ratio_range he hf).1.le,norm_mul,phase_norm_one,
    mul_one,norm_mul,phaseGeo,norm_mul,phase_norm_one,mul_one,phase_free_norm hx hu,sq]

theorem far_factor (hq : 0 ≤ q) (ha : 0 ≤ a) (hh : a ≤ 1/400)
    (hv : 0 ≤ v) (hl : v ≤ 1/100) (hu : g ≤ v)
    (he : v-g ≤ 4/10^8*v) (hc : 0 ≤ d) (hd : d+11*a+4/10^8 ≤ 1/2)
    (hA : 1-v/2-9*a*v ≤ w) (hB : w*b ≤ q*(1-g+2*a*g)) :
    b ≤ q*(1-d*v) := by
  have hw : 0 < w := by
    linarith only [hA,hl,mul_le_mul_of_nonneg_right hh hv]
  have hb : 0 ≤ 1-d*v := by
    linarith only [hl,mul_le_mul_of_nonneg_right hd hv,hv,mul_nonneg ha hv]
  have ht : 1-g+2*a*g ≤ (1-v/2-9*a*v)*(1-d*v) := by
    linarith only [he,mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_right hd hv,
      mul_nonneg hc (sq_nonneg v),show 0 ≤ a*d*v^2 by positivity]
  apply le_of_mul_le_mul_left _ hw
  rw [mul_left_comm w q]
  exact hB.trans (mul_le_mul_of_nonneg_left
    (ht.trans (mul_le_mul_of_nonneg_right hA hb)) hq)

end Patterns.Weighted.AxisFlow
