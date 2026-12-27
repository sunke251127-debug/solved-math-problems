import Patterns.AxisFlowOuterLimit

/-!
# A single integral at large scores

Only the central interval remains. The error
is explicit in the standardized pattern width.
There is no restriction on the size of this
width in the first two results.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.central_bound (h : SaddlePoint c z x) (hr : h.range)
    (hq : OuterSmall c.k (waveCut x (outerAngle c.p))) (hu : 0 ≤ u)
    (d : ArcSide) (m : WaveMode) (w : WavePart)
    (hf : ∀ v, 10 ≤ v → (c.p:ℝ)*v ≤ 2*waveSD c z x →
      |∫ t in (10:ℝ)..v, h.track d w m t| ≤ u) :
    |w.read (h.full d m)-h.centralTrack d m w| ≤ 3/10^12+u/π := by
  obtain ⟨ha,hb⟩ := outer_angle hr.1
  rcases le_total (waveSD c z x*outerAngle c.p) 10 with hl|hl
  · exact (h.outer_short hr ha.le hl hq d m w).trans (le_add_of_nonneg_right
      (div_nonneg hu Real.pi_pos.le))
  have hk := hr.2.1
  have hi (a b : ℝ) : IntervalIntegrable (h.track d w m) volume a b :=
    (h.track_continuous (by omega : 2 ≤ c.k) d w m).intervalIntegrable a b
  have ht : (c.p:ℝ)*(waveSD c z x*outerAngle c.p) ≤ 2*waveSD c z x := by
    have hp : 0 < (c.p:ℝ) := Nat.cast_pos.mpr c.hp
    rw [outerAngle,mul_left_comm,mul_div_cancel₀ _ hp.ne',mul_comm]
  apply (abs_sub_le _ (h.prefixTrack d m w (waveSD c z x*outerAngle c.p)) _).trans
  refine add_le_add (h.outer_read hr ha.le hb hq d m w) ?_
  rw [prefixTrack,centralTrack,← intervalIntegral.integral_add_adjacent_intervals
    (hi 0 10) (hi 10 (waveSD c z x*outerAngle c.p)),add_div,add_sub_cancel_left,
    abs_div,abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right (hf _ hl ht) Real.pi_pos.le

theorem SaddlePoint.central_only (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z)
    (hq : OuterSmall c.k (waveCut x (outerAngle c.p)))
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    |w.read (h.full d m)-h.centralTrack d m w| ≤
      3/10^12+trackCost (trackRatio c z x)/π :=
  h.central_bound hr hq (track_cost_pos h.track_ratio_pos.le).le d m w
    (fun _ hv ht => h.track_outer hr he hv ht d m w)

theorem SaddlePoint.central_large (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (hk : 5000000 ≤ c.k)
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    |w.read (h.full d m)-h.centralTrack d m w| ≤
      3/10^12+trackCost (trackRatio c z x)/π :=
  h.central_only hr he (h.outer_small hr hk) d m w

theorem SaddlePoint.central_large_ten (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (hk : 5000000 ≤ c.k)
    (hl : trackRatio c z x ≤ 10) (d : ArcSide) (m : WaveMode) (w : WavePart) :
    |w.read (h.full d m)-h.centralTrack d m w| ≤ 11/10^7 :=
  (h.central_large hr he hk d m w).trans (track_cost_small h.track_ratio_pos.le hl)

end Patterns.Weighted.AxisFlow
