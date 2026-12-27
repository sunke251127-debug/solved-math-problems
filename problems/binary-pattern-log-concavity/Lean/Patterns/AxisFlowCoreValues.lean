import Patterns.AxisFlowCoreForms
import Patterns.AxisFlowWaveSpan

/-!
# The same normalization for every coordinate

The physical scale is the standard deviation
divided by the majorant mass. The center is a
positive scalar multiple of the true coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g L : ℝ} {X : ℂ} {f F : ArcTriple}

def coreFactor (c : Center) (z x : ℝ) :=
  waveSD c z x/waveMass c z x c.k

def coreMass (c : Center) (z x : ℝ) :=
  coreFactor c z x*(c.row z c.k*x^c.n)

def SaddlePoint.full (h : SaddlePoint c z x) (d : ArcSide) (m : WaveMode) :=
  (m.data (h.panel d) c z (saddleScale c)).times (coreMass c z x)

def SaddlePoint.slice (h : SaddlePoint c z x) (d : ArcSide) (m : WaveMode) (w : WavePart) :=
  coreFactor c z x*
    (waveSlice x (waveSpan x) c.n (w.integrand m (h.panel d) c z)).re

theorem SaddlePoint.factor_pos (h : SaddlePoint c z x) : 0 < coreFactor c z x :=
  div_pos h.sd_pos (h.mass_pos _)

theorem SaddlePoint.core_pos (h : SaddlePoint c z x) (hr : h.range) :
    0 < coreMass c z x :=
  mul_pos h.factor_pos (mul_pos (h.count_pos hr) (pow_pos h.center.1.1 _))

theorem SaddlePoint.core_one (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide) :
    ((h.panel d).basic c z (saddleScale c)).mid = 1 := by
  rw [ArcPanel.basic_eq _ c h.weight.le]
  exact (h.panel d).center (h.count_pos hr)

theorem SaddlePoint.core_count (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide) :
    (h.full d .count).mid = coreMass c z x := by
  change coreMass c z x*((h.panel d).basic c z (saddleScale c)).mid = _
  rw [h.core_one hr,mul_one]

theorem SaddlePoint.core_score (h : SaddlePoint c z x) (d : ArcSide) :
    arcScore c.k (saddleScale c) (h.full d .count) = coreMass c z x^2*h.score := by
  unfold full
  rw [score_times]
  rfl

theorem SaddlePoint.core_slope (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide) :
    coreQuartic c.k (saddleScale c) (d.orient*slopeMove c.p x (Density.share c.p x z)/(c.p:ℝ)^2)
      (h.full d .count) (h.full d .move) (h.full d .rate) = coreMass c z x^4*h.signedBound d := by
  rw [← h.adjust_quotient]
  exact quartic_times _ _ _ _ _ _ _ (h.core_one hr d)

end Patterns.Weighted.AxisFlow
