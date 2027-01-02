import Patterns.AxisFlowTailUniversal

/-!
# A lower bound for a possible competing score

The count coordinate of the slope estimate is
available after the switch at every weight.
The curvature target is nonnegative, and the
square of the skew can only improve the score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

open scoped Real

theorem SlopeSample.score_floor {F G H : ArcTriple}
    (h : SlopeSample F G H B D A L (1/100)) (hb : 0 ≤ B)
    (hy : AbsBound (1/t^2) (1/100/100))
    (ha : AbsBound (((k:ℝ)+1)/t^2-1) (1/100/100))
    (hs : arcScore k t F = F.mid^2*w) : -1/40 < w := by
  have hm : 0 < F.mid := by linarith only [h.lower]
  have hc := mul_le_mul_of_nonneg_right (show -1/100 ≤ F.curv by
    linarith only [h.countCurv.limits.1,hb]) hm.le
  have hh := ((h.curvature.mul h.curvature).mul hy).limits.2
  rw [← mul_div_assoc,mul_one] at hh
  have ht : -21/1000 ≤ F.pair F t := by
    unfold ArcTriple.pair
    linarith only [hc,h.middle.limits.2,hh,sq_nonneg F.skew]
  have hu : 0 ≤ ((k:ℝ)+1)/t^2 := by positivity
  have hv := mul_le_mul_of_nonneg_left ht hu
  unfold arcScore at hs
  apply lt_of_mul_lt_mul_left _ (sq_pos_of_pos hm).le
  linarith only [hs,hv,ha.limits.2,pow_le_pow_left₀ (by norm_num) h.lower 2]

theorem SaddlePoint.tail_floor (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) : -1/40 < h.score := by
  have hm := h.model_estimate hr hk (o:=.after) (by simp [slopeSide])
  have ht := h.sample hr hk .after (E:=1/100) le_rfl hm
  obtain ⟨hy,ha⟩ := slope_rounding hk (E:=1/100) (by norm_num)
  apply ht.score_floor (by unfold countTarget; positivity) hy ha
  rw [h.normal_count,score_times,h.core_score]
  simp only [ArcTriple.times,h.core_count hr]
  ring

end Patterns.Weighted.AxisFlow
