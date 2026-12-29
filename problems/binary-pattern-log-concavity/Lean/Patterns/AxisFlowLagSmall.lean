import Patterns.AxisFlowLagPairs

/-!
# Width at least five with two slots and parameter 4

Each reduction checks both adjacent inequalities on
all the strips, including the two short end strips.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid

variable {p h s n t i j a b d k q : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace LagGrid

set_option maxHeartbeats 3900000 in
theorem low_pair_valid : Valid 2 4 (Grid.two 0 2) := by
  apply checks_valid (by decide)
  simp only [Grid.two,checks,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

end LagGrid

end Patterns.Weighted.AxisFlow
