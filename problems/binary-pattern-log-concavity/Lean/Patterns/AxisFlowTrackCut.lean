import Patterns.AxisFlowTrackShoulder

/-!
# Combining the integrated error with the original truncation

Keep the central interval and the part beyond
the first estimate. The latter interval can be
empty. The bound applies before any division by
the central count.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real ComplexConjugate

def SaddlePoint.centralTrack (h : SaddlePoint c z x) (d : ArcSide) (m : WaveMode)
    (w : WavePart) :=
  (∫ u in (0:ℝ)..10, h.track d w m u)/π

def SaddlePoint.outerTrack (h : SaddlePoint c z x) (d : ArcSide) (m : WaveMode)
    (w : WavePart) :=
  (∫ u in trackGate c z x..trackEnd c z x, h.track d w m u)/π

theorem SaddlePoint.track_split (h : SaddlePoint c z x) (hk : 2 ≤ c.k)
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    h.slice d m w-(h.centralTrack d m w+h.outerTrack d m w) =
      (∫ u in (10:ℝ)..trackGate c z x, h.track d w m u)/π := by
  have hi (a b : ℝ) : IntervalIntegrable (h.track d w m) volume a b :=
    (h.track_continuous hk d w m).intervalIntegrable a b
  rw [h.slice_track hk,centralTrack,outerTrack,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi 0 (trackGate c z x)) (hi _ (trackEnd c z x)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 10) (hi 10 (trackGate c z x))]
  ring

theorem SaddlePoint.track_cut (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z)
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    |w.read (h.full d m)-(h.centralTrack d m w+h.outerTrack d m w)| ≤
      3/10^12+trackCost (trackRatio c z x)/π := by
  have hk := hr.2.1
  apply (abs_sub_le _ (h.slice d m w) _).trans
  rw [h.track_split (by omega : 2 ≤ c.k),abs_div,abs_of_pos Real.pi_pos]
  exact add_le_add (h.core_error hr d m w)
    (div_le_div_of_nonneg_right (h.track_first hr he d m w) Real.pi_pos.le)

theorem track_cost_small (hq : 0 ≤ q) (hl : q ≤ 10) :
    3/10^12+trackCost q/π ≤ 11/10^7 := by
  have ha := pow_le_pow_left₀ (show 0 ≤ 1+20*q by positivity)
    (by linarith only [hl] : 1+20*q ≤ 201) 2
  have hb : 1874+150*q ≤ 3374 := by linarith only [hl]
  have he : trackCost q ≤ 333/10^8 := by
    rw [trackCost,trackBudget]
    linarith only [mul_le_mul ha hb (by positivity) (by norm_num)]
  have ht := div_le_div₀ (by norm_num) he (by norm_num : (0:ℝ) < 31/10)
    (by linarith only [Real.pi_gt_d2] : 31/10 ≤ π)
  linarith only [ht]

theorem SaddlePoint.track_ten (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (hl : trackRatio c z x ≤ 10)
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    |w.read (h.full d m)-(h.centralTrack d m w+h.outerTrack d m w)| ≤ 11/10^7 :=
  (h.track_cut hr he d m w).trans (track_cost_small h.track_ratio_pos.le hl)

end Patterns.Weighted.AxisFlow
