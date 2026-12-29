import Patterns.AxisFlowEntryTrial

/-!
# A uniform test at the chosen share

The difference after clearing the denominator is
quadratic in the geometric mean. Both nonconstant
coefficients are positive, so the endpoint is enough.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem entry_margin (hg : 0 ≤ g) (ht : g ≤ 24/7)
    (hd : 53/2-g ≤ d) (hv : g*(1+g)-1/400 ≤ v)
    (hs : 0 ≤ 57/2+g-3493/4000*d) :
    (57/2+g-3493/4000*d)^2 <
      99999/100000*(g*(1+g)+3493/4000*v+3493/4000*(1-(3493/4000)^2)*d^2) := by
  have hu : 57/2+g-3493/4000*d ≤ 57/2+g-3493/4000*(53/2-g) := by linarith only [hd]
  have hh : 0 ≤ 53/2-g := by linarith only [ht]
  linarith only [ht,hv,pow_le_pow_left₀ hg ht 2,pow_le_pow_left₀ hs hu 2,
    pow_le_pow_left₀ hh hd 2]

end Patterns.Weighted.AxisFlow
