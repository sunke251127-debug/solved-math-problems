import Patterns.AxisFlowSlopeTargets

/-!
# The nine targets and their real error tolerances

Each coordinate is tested after the same real scaling.
The move normalization has already been included in
the readings.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {k : ℕ} {c : Center} {F G H : ArcTriple}
  {a b d i j l m q o t u v w x y z B C D I E : ℝ}

def slopeModel (o : ArcSide) (c : Center) (z x : ℝ) : WaveMode → ArcTriple
  | .count => ⟨1,countTarget (focusDrift c z x),0⟩
  | .move => ⟨0,0,moveTarget o.orient (focusDrift c z x)⟩
  | .rate => ⟨slopeCurve o c z x,
    rateTarget (focusDrift c z x) (slopeGain c z x) (slopeCurve o c z x),0⟩

def SaddlePoint.modelError (h : SaddlePoint c z x) (o : ArcSide) (u E : ℝ) : Prop :=
  ∀ (m : WaveMode) (w : WavePart),
    |u*w.read (h.normalized o m)-w.read (slopeModel o c z x m)| ≤ E

theorem SaddlePoint.sample (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (o : ArcSide) (he : E ≤ 1/100)
    (hm : h.modelError o u E) :
    SlopeSample ((h.normalized o .count).times u) ((h.normalized o .move).times u)
      ((h.normalized o .rate).times u) (countTarget (focusDrift c z x))
      (slopeCurve o c z x) (rateTarget (focusDrift c z x) (slopeGain c z x) (slopeCurve o c z x))
      (moveTarget o.orient (focusDrift c z x)) E := by
  have hd := h.curve_le hr hk o
  obtain ⟨ha,hb⟩ := h.gain_le hr hk
  obtain ⟨hc,ht,hi⟩ := slope_limits h.drift_pos.le (h.drift_le hr hk) ha hb hd o.abs_orient
  refine ⟨he,hm .count .mid,hm .count .curv,?_,?_,?_,hm .move .skew,hm .rate .mid,
    hm .rate .curv,?_,hc,hd,ht,hi⟩
  · simpa only [AbsBound,ArcTriple.times,WavePart.read,slopeModel,sub_zero] using hm .count .skew
  · simpa only [AbsBound,ArcTriple.times,WavePart.read,slopeModel,sub_zero] using hm .move .mid
  · simpa only [AbsBound,ArcTriple.times,WavePart.read,slopeModel,sub_zero] using hm .move .curv
  · simpa only [AbsBound,ArcTriple.times,WavePart.read,slopeModel,sub_zero] using hm .rate .skew

end Patterns.Weighted.AxisFlow
