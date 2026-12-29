import Patterns.AxisFlowPackEdges
import Patterns.AxisFlowPackRange3To9
import Patterns.AxisFlowPackRange10To16
import Patterns.AxisFlowPackRange17To24
import Patterns.AxisFlowPackRange25To29
import Patterns.AxisFlowPackRange30To33
import Patterns.AxisFlowPackRange34To40
import Patterns.AxisFlowPackRange41To45
import Patterns.AxisFlowPackRange46To49
import Patterns.AxisFlowPackRange50To53

/-!
# All charts for widths two through 54

There are 119 intervals in all. Each proof below covers
the full nonnegative real axis, including all the joining
points between adjacent intervals.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

variable {p : ℕ} {g : ℝ}

theorem covered (hp : 2 ≤ p) (hu : p ≤ 54) (hg : 0 ≤ g) : Covered p g := by
  by_cases h : p=2
  · subst p
    exact cover2 hg
  by_cases h9 : p ≤ 9
  · exact widths3_9 (by omega) h9 hg
  by_cases h16 : p ≤ 16
  · exact widths10_16 (by omega) h16 hg
  by_cases h24 : p ≤ 24
  · exact widths17_24 (by omega) h24 hg
  by_cases h29 : p ≤ 29
  · exact widths25_29 (by omega) h29 hg
  by_cases h33 : p ≤ 33
  · exact widths30_33 (by omega) h33 hg
  by_cases h40 : p ≤ 40
  · exact widths34_40 (by omega) h40 hg
  by_cases h45 : p ≤ 45
  · exact widths41_45 (by omega) h45 hg
  by_cases h49 : p ≤ 49
  · exact widths46_49 (by omega) h49 hg
  by_cases h53 : p ≤ 53
  · exact widths50_53 (by omega) h53 hg
  have : p=54 := by omega
  subst p
  exact cover54 hg

end Packed
end Patterns.Weighted.AxisFlow
