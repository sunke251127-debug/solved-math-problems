import Patterns.AxisFlowCentralGaussian

/-!
# Endpoint and integrated errors of the real track

The boundary correction is below one part in ten
billion even using only the rough bounds on the two
polynomial coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Filter MeasureTheory

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ} {f φ : ℝ → ℝ}

open scoped Real

theorem central_endpoint_error (he : 1/2 ≤ bellHeight e) (hf : bellHeight e ≤ 1)
    (hb : |b| ≤ 2) (hd : |d| ≤ 2) (a : ℝ) :
    |(∫ u in (0:ℝ)..10, centralGaussian e a b d u)-thinMass e*a| ≤ 1/10^10 := by
  have hh : AbsBound (bellHeight e) 1 := by
    rw [AbsBound,abs_of_nonneg (by linarith only [he])]
    exact hf
  have hc : AbsBound (bellModel 10) (1/10^15) :=
    (abs_of_pos (bell_weight 10).1).trans_le central_endpoint
  have hs := ((show AbsBound 10 10 by norm_num [AbsBound]).mul (show AbsBound b 2 from hb)).add
    ((show AbsBound 1000 1000 by norm_num [AbsBound]).mul (show AbsBound d 2 from hd))
  rw [central_gaussian_area,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact ((hh.mul hs).mul hc).relax (by norm_num)

theorem SaddlePoint.central_integrated (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (i : WavePart) (m : WaveMode) (o : ArcSide) :
    |m.normalizer c z x*(∫ u in (0:ℝ)..10, h.track o i m u)-
      thinMass (Density.share c.p x z)*i.read (slopeModel o c z x m)| ≤
        (c.p:ℝ)/waveSD c z x*5805+1/10^9 := by
  have hf : Continuous (fun u => m.normalizer c z x*h.track o i m u) :=
    continuous_const.mul (h.track_continuous (by omega) o i m)
  have hd : 0 ≤ (c.p:ℝ)/waveSD c z x := div_nonneg (Nat.cast_nonneg _) h.sd_pos.le
  have hg := central_gaussian_continuous (Density.share c.p x z) (i.read (slopeModel o c z x m))
    (centralSecond i m o c z x) (centralFourth i m o c z x)
  have he := central_area hd hf hg (fun u hu hw => by
    rw [← central_moments]
    exact h.central_point_error hr hk i m o hu hw)
  rw [intervalIntegral.integral_const_mul] at he
  obtain ⟨ha,hb⟩ := h.moment_limits hr hk i m o
  have hh := central_endpoint_error h.height_range.1 h.height_range.2 ha hb
    (i.read (slopeModel o c z x m))
  apply (abs_sub_le _ (∫ u in (0:ℝ)..10, centralGaussian (Density.share c.p x z)
    (i.read (slopeModel o c z x m)) (centralSecond i m o c z x) (centralFourth i m o c z x) u) _).trans
  linarith only [he,hh]

end Patterns.Weighted.AxisFlow
