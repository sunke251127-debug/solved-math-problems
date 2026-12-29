import Patterns.AxisFlowPackChain

/-!
# Compact determinant at widths 46 to 49

The triples list successive right endpoints and digit sizes.
Each chain is evaluated in the kernel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem widths46_49 {p : ℕ} {g : ℝ} (hp : 46 ≤ p) (hu : p ≤ 49)
    (hg : 0 ≤ g) : Covered p g := by
  obtain rfl|rfl|rfl|rfl : p=46 ∨ p=47 ∨ p=48 ∨ p=49 := by omega
  · exact from_zero 46 [⟨3,2,771⟩,⟨3,1,932⟩,⟨1,0,697⟩] hg (by decide +kernel)
  · exact from_zero 47 [⟨3,2,786⟩,⟨3,1,951⟩,⟨1,0,711⟩] hg (by decide +kernel)
  · exact from_zero 48 [⟨3,2,802⟩,⟨3,1,970⟩,⟨1,0,724⟩] hg (by decide +kernel)
  · exact from_zero 49 [⟨3,2,818⟩,⟨3,1,990⟩,⟨1,0,738⟩] hg (by decide +kernel)

end Packed
end Patterns.Weighted.AxisFlow
