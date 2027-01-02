import Patterns.AxisFlowSlopeUnits

/-!
# Preserving the finite-row slope under normalization

The move readings enter the quartic in degree two.
Consequently the square of their normalization cancels
the change in the coefficient exactly.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

def WaveMode.normalizer (m : WaveMode) (c : Center) (z x : ℝ) :=
  match m with
  | .move => slopeUnit c z x
  | _ => 1

def SaddlePoint.normalized (h : SaddlePoint c z x) (o : ArcSide) (m : WaveMode) :=
  (h.full o m).times (m.normalizer c z x)

theorem quartic_rescale (k : ℕ) (t v u : ℝ) (f g h : ArcTriple) :
    coreQuartic k t v f (g.times u) h = coreQuartic k t (v*u^2) f g h := by
  rw [coreQuartic,ArcTriple.times_pair,coreQuartic]
  change ((k:ℝ)+1)/t^2*(2*f.mid*(h.mid*f.pair f t-f.mid*f.pair h t)-
    v*(f.mid^2*(u^2*g.pair g t)-(u*g.mid)^2*f.pair f t)) = _
  ring

theorem ArcTriple.times_one (f : ArcTriple) : f.times 1 = f := by
  simp [times]

theorem SaddlePoint.normal_count (h : SaddlePoint c z x) (o : ArcSide) :
    h.normalized o .count = h.full o .count := ArcTriple.times_one _

theorem SaddlePoint.normal_rate (h : SaddlePoint c z x) (o : ArcSide) :
    h.normalized o .rate = h.full o .rate := ArcTriple.times_one _

theorem SaddlePoint.normal_slope (h : SaddlePoint c z x) (hr : h.range) (o : ArcSide) :
    coreQuartic c.k (saddleScale c) (o.orient*slopeWeight c z x)
      (h.normalized o .count) (h.normalized o .move) (h.normalized o .rate) =
        coreMass c z x^4*h.signedBound o := by
  rw [h.normal_count,h.normal_rate,normalized,WaveMode.normalizer,quartic_rescale,h.unit_sq]
  have hs := h.spread_pos
  have he : o.orient*slopeWeight c z x*(slopeSpread c z x/(c.p:ℝ)^2) =
      o.orient*slopeBeta c z x/(c.p:ℝ)^2 := by
    rw [slopeWeight,mul_assoc,div_mul_div_cancel₀ hs.ne',← mul_div_assoc]
  rw [he]
  exact h.core_slope hr o

end Patterns.Weighted.AxisFlow
