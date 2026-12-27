import Patterns.AxisFlowArcRead

/-!
# The centered marked observable

The length mark disappears at the target coefficient.
A constant and a linear function of the score can be
chosen independently, without affecting a second difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X : ℂ}

variable (A : ArcPanel)

def ArcPanel.rateCoeff (c : Center) (z : ℝ) (i n : ℕ) :=
  (A.lengthMark*n*atLength main c n i z+z*atLength marked c n i z) -
    (A.lengthMark*c.n+A.offsetMark+A.scoreMark*i)*atLength main c n i z +
    A.adjust*A.diffCoeff c z i n

theorem ArcPanel.rate_series (c : Center) (hi : 1 ≤ i) (z : ℝ) :
    ArcSeries (A.rateCoeff c z i) (A.rateWave c z i) :=
  ((arc_words_mark c i z A.lengthMark).sub ((arc_words c i z).scale
    (A.lengthMark*c.n+A.offsetMark+A.scoreMark*i))).add ((A.diff_series c hi z).scale A.adjust)

theorem ArcPanel.read_response (hn : 2 ≤ c.n) (hi : 1 ≤ i) (hz : 0 < z)
    (hr : 0 < c.row z i) :
    A.reading c z i (A.rateWave c z i) = A.response c z i := by
  unfold ArcPanel.response
  apply A.read_rule (A.rate_series c hi z) hz.le
  rw [ArcPanel.rateCoeff,A.diff_coeff hn hz.le hr,original c i hz.le,marked_mean hz hr]
  ring

end Patterns.Weighted.AxisFlow
