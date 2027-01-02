import Patterns.AxisFlowRowGridSmall

/-!
# Blocks of four slots at width four

The two spectral parameters both range from zero to
thirteen. Swapping them leaves the convolution unchanged.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid

variable {p h s n t i j a b d k : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace RowGrid

def square : List Corner := [⟨0,0,0,0⟩,⟨0,13,0,0⟩,⟨0,26,0,169⟩]

set_option maxHeartbeats 4400000 in
theorem square_valid : Valid 4 4 7 square := by
  apply checks_valid (by decide)
  simp only [square,checks,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

end RowGrid

end Patterns.Weighted.AxisFlow
