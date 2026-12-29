import Patterns.AxisFlowPackChain

/-!
# Compact determinant at widths 41 to 45

The triples list successive right endpoints and digit sizes.
Each chain is evaluated in the kernel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem widths41_45 {p : ℕ} {g : ℝ} (hp : 41 ≤ p) (hu : p ≤ 45)
    (hg : 0 ≤ g) : Covered p g := by
  obtain rfl|rfl|rfl|rfl|rfl : p=41 ∨ p=42 ∨ p=43 ∨ p=44 ∨ p=45 := by omega
  · exact from_zero 41 [⟨3,2,692⟩,⟨3,1,837⟩,⟨1,0,630⟩] hg (by decide +kernel)
  · exact from_zero 42 [⟨3,2,708⟩,⟨3,1,856⟩,⟨1,0,643⟩] hg (by decide +kernel)
  · exact from_zero 43 [⟨3,2,724⟩,⟨3,1,875⟩,⟨1,0,657⟩] hg (by decide +kernel)
  · exact from_zero 44 [⟨3,2,739⟩,⟨3,1,894⟩,⟨1,0,670⟩] hg (by decide +kernel)
  · exact from_zero 45 [⟨3,2,755⟩,⟨3,1,913⟩,⟨1,0,684⟩] hg (by decide +kernel)

end Packed
end Patterns.Weighted.AxisFlow
