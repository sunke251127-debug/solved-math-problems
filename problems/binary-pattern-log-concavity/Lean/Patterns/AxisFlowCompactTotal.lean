import Patterns.AxisFlowCompactScan

/-!
# One lower bound for the whole compact scan

All widths have total spread strictly greater than
1199. This common bound leaves the individual estimates
available when a width-dependent constant is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem CompactScan.total (h : CompactScan c z x) : 1199 < waveSD c z x^2 := by
  have hp : 1 ≤ c.p := c.hp
  rcases (by omega : c.p=1 ∨ c.p=2 ∨ c.p=3 ∨ 4 ≤ c.p) with he|he|he|he
  · exact (h.one he).2
  · exact lt_trans (by norm_num) (h.two he).2
  · exact lt_trans (by norm_num) (h.three he).2
  exact lt_trans (by norm_num) (h.four he).2.2

end Patterns.Weighted.AxisFlow
