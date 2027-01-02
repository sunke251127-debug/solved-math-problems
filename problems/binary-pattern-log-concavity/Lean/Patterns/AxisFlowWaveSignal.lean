import Patterns.AxisFlowWaveEdge
import Patterns.AxisFlowSaddleAdjust

/-!
# Integer displacement in the marked integrand

Collect the geometric displacement and the
integer shift before multiplying the tiling
polynomial. Neither term uses a root at the
moving point.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

def waveShift (d : ArcSide) (c : Center) (z x : ℝ) (X : ℂ) :=
  (↑((slotsAt c:ℝ)*(d.orient*slopeMove c.p x (Density.share c.p x z))):ℂ)*
    (d.phase x X-1)

def waveSignal (d : ArcSide) (c : Center) (z x : ℝ) (i : ℕ) (X : ℂ) :=
  (saddleTilt c.p x:ℂ)*(↑(i+degreeShift c:ℕ)+1:ℂ)*waveDelta x X+waveShift d c z x X

theorem SaddlePoint.signal_zero (h : SaddlePoint c z x) (d : ArcSide) (i : ℕ) :
    waveSignal d c z x i x = 0 := by
  have hx : (x:ℂ) ≠ 0 := by exact_mod_cast h.center.1.1.ne'
  cases d <;> simp [waveSignal,waveDelta,wave_g_real,waveShift,ArcSide.phase,div_self hx]

theorem SaddlePoint.shift_wave (h : SaddlePoint c z x) (d : ArcSide) (i : ℕ) (X : ℂ) :
    ((h.panel d).adjust:ℂ)*(h.panel d).diffWave c z i X =
      waveShift d c z x X*arcWords c i z X := by
  rw [ArcPanel.diffWave,← mul_assoc,← Complex.ofReal_mul,h.adjust_product,arcMove]
  change _*(d.phase x X*arcWords c i z X-arcWords c i z X) = _
  unfold waveShift
  ring

theorem wave_collect (F V W U A B C H J M T R E : ℂ)
    (hc : A-B = C+E) (he : E*(R+U) = M*U) :
    F*(A*(V+U*W)-U*M*W+J*T)-B*(F*(V+U*W))+H*(F*(V+U*W)) =
      F*((C+H)*(V+U*W)+E*(V-R*W)+J*T) := by
  rw [mul_comm U M,← he,sub_eq_iff_eq_add.mp hc]
  ring

end Patterns.Weighted.AxisFlow
