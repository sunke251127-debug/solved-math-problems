import Patterns.AxisFlowWaveSignal

/-!
# A polynomial formula for the entire marked wave

Keep the separation from the fixed positive root
in the boundary term. This identity applies to
every point of the circle and every score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

def waveBody (S Z U R E J H : ℂ) (r : ℕ) :=
  H*waveValue S Z U r+E*(waveF S Z (r+1)-R*waveF S Z r)+J*waveMark S Z U r

def waveIntegrand (d : ArcSide) (c : Center) (z x : ℝ) (i : ℕ) (X : ℂ) :=
  waveBody (arcStep c.p X) (z*X^c.p) (boundary c) (Density.root c.p z x) (waveEdge c z x)
    (waveJ c.p x X) (waveSignal d c z x i X) (i+rowShift c)

theorem wave_words (c : Center) (i : ℕ) (z : ℝ) (X : ℂ) :
    arcWords c i z X = arcFree (i+degreeShift c) (offset c) X*
      waveValue (arcStep c.p X) (z*X^c.p) (boundary c) (i+rowShift c) := by
  rw [arcWords,wave_row,Complex.ofReal_natCast]

theorem SaddlePoint.rate_wave (h : SaddlePoint c z x) (d : ArcSide) (i : ℕ) (X : ℂ) :
    (h.panel d).rateWave c z i X =
      arcFree (i+degreeShift c) (offset c) X*waveIntegrand d c z x i X := by
  rw [ArcPanel.rateWave,h.shift_wave,wave_words,arcWordsMark]
  have hj : waveJ c.p x X =
      (saddleTilt c.p x:ℂ)*arcCost c.p X-(waveRate c.p x:ℂ)*arcStep c.p X := rfl
  rw [show (h.panel d).lengthMark = saddleTilt c.p x from rfl,
    wave_row_mark _ _ _ _ _ _ _ X (wave_rate_cast h.loss) hj,Complex.ofReal_natCast]
  unfold waveIntegrand waveBody waveSignal waveValue
  exact wave_collect _ _ _ _ _ _ _ _ _ _ _ _ _ (wave_offset h.loss i z X) h.edge_cast

end Patterns.Weighted.AxisFlow
