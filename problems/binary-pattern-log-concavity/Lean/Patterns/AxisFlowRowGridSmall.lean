import Patterns.AxisFlowRowGridPairs

/-!
# Blocks of two and three slots at width four

A single spectral parameter ranges from zero to four
or thirteen. Its two endpoints give three unordered pairs.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid

variable {p h s n t i j a b d k : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace RowGrid

def short := Grid.two 0 4

def triple := Grid.two 0 13

set_option maxHeartbeats 2400000 in
theorem short_valid : Valid 4 2 3 short := by
  apply checks_valid (by decide)
  simp only [short,Grid.two,checks,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
theorem triple_valid : Valid 4 3 5 triple := by
  apply checks_valid (by decide)
  simp only [triple,Grid.two,checks,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

end RowGrid

end Patterns.Weighted.AxisFlow
