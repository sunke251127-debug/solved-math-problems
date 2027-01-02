import Patterns.AxisFlowLagThree

/-!
# Width at least five with four slots and parameter 8

Each reduction checks both adjacent inequalities on
all the strips, including the two short end strips.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid

variable {p h s n t i j a b d k q : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace LagGrid

def low_square : List Corner := [⟨0,0,0,0⟩,⟨0,8,0,0⟩,⟨0,16,0,64⟩]

set_option maxHeartbeats 9800000 in
theorem low_square_valid : Valid 4 8 low_square := by
  apply checks_valid (by decide)
  simp only [low_square,checks,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

end LagGrid

end Patterns.Weighted.AxisFlow
