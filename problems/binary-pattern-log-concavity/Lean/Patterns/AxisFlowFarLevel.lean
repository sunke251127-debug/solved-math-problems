import Patterns.AxisFlowFarLoad

/-!
# Bounds for the comparison level and exponent

Control the signed level without assuming the odd
gap is positive. The lower bound on the exponent
uses the strict inequality in the activity range.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_odd_level (hj : 1000000000000000000 ≤ j)
    (ht : 0 ≤ t) (hl : (j:ℝ)*loss j t ≤ 3) :
    oddGap j t ≤ 1001/1000-(j:ℝ)*loss j t := by
  have hs := (thin_scale (le_refl ((j:ℝ)+1))).2
  have hm := remote_scale hj
  have he : 0 ≤ loss j t := by unfold loss; positivity
  rw [oddGap]
  linarith only [hs,hl,mul_le_mul_of_nonneg_right hm.le (mul_nonneg (Nat.cast_nonneg j) he),
    mul_nonneg (by linarith only [hm] : 0 ≤ scale 1 j) he]

theorem FarCandidate.level (h : FarCandidate P K c z x b) :
    -2 ≤ farLevel P K z ∧ farLevel P K z ≤ 1 ∧ c.gap z ≤ farLevel P K z := by
  obtain ⟨hl,hu,_⟩ := h.load_data
  unfold farLevel
  refine ⟨by linarith only [hu],by linarith only [hl],?_⟩
  rw [h.obstacle.1.1.2.2.1.2.2]
  have ht : 0 ≤ z/(P:ℝ)^2 := by linarith only [h.region.2.2.1]
  exact (min_le_right _ _).trans (far_odd_level (h.cutoff.trans (le_firstOddAtLeast K)) ht hu)

theorem FarCandidate.rate (h : FarCandidate P K c z x b) :
    40 ≤ farRate P K z := by
  have ht : 0 < z/(P:ℝ)^2 := by linarith only [h.region.2.2.1]
  rw [farRate,le_div_iff₀ (Real.sqrt_pos.mpr ht)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt ht.le]
  linarith only [h.region.2.2.2.2,Nat.cast_nonneg (α:=ℝ) (firstOddAtLeast K)]

end Patterns.Weighted.AxisFlow
