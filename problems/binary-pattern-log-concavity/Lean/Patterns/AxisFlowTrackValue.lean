import Patterns.AxisFlowTrackMirror

/-!
# The real part on the standardized line

The physical standard deviation is positive. Use
its reciprocal to pull all nine real readings
back to a common coordinate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real ComplexConjugate

theorem SaddlePoint.angle_continuous (h : SaddlePoint c z x) (hk : 2 ≤ c.k)
    (d : ArcSide) (w : WavePart) (m : WaveMode) :
    Continuous (h.atAngle d w m) := by
  have hh : Continuous (fun t => w.integrand m (h.panel d) c z (arcPoint x t)) :=
    w.continuous m (h.panel d) hk z
  unfold atAngle arcPhase
  fun_prop

theorem SaddlePoint.angle_reflect (h : SaddlePoint c z x) (hk : 2 ≤ c.k)
    (d : ArcSide) (w : WavePart) (m : WaveMode) (t : ℝ) :
    conj (h.atAngle d w m t) = h.atAngle d w m (-t) := by
  have hh : conj (w.integrand m (h.panel d) c z (arcPoint x t)) =
      w.integrand m (h.panel d) c z (arcPoint x (-t)) :=
    w.reflect m (h.panel d) hk z t
  rw [atAngle,atAngle,map_div₀,map_mul,hh,track_phase,Complex.conj_ofReal]

def SaddlePoint.track (h : SaddlePoint c z x) (d : ArcSide) (w : WavePart) (m : WaveMode)
    (u : ℝ) := (h.atAngle d w m (u/waveSD c z x)).re

theorem SaddlePoint.track_continuous (h : SaddlePoint c z x) (hk : 2 ≤ c.k)
    (d : ArcSide) (w : WavePart) (m : WaveMode) :
    Continuous (h.track d w m) :=
  Complex.continuous_re.comp ((h.angle_continuous hk d w m).comp
    (continuous_id.div_const (waveSD c z x)))

theorem SaddlePoint.track_even (h : SaddlePoint c z x) (hk : 2 ≤ c.k)
    (d : ArcSide) (w : WavePart) (m : WaveMode) (u : ℝ) :
    h.track d w m (-u) = h.track d w m u := by
  rw [track,track,neg_div,← h.angle_reflect hk,Complex.conj_re]

def trackEnd (c : Center) (z x : ℝ) := waveSD c z x*waveSpan x

theorem SaddlePoint.track_pos (h : SaddlePoint c z x) :
    0 < trackEnd c z x := mul_pos h.sd_pos (wave_span_pos h.center.1.1 h.center.1.2)

end Patterns.Weighted.AxisFlow
