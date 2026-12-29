import Patterns.AxisFlowPackChain

/-!
# Compact determinant at widths 30 to 33

The triples list successive right endpoints and digit sizes.
Each chain is evaluated in the kernel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem widths30_33 {p : ℕ} {g : ℝ} (hp : 30 ≤ p) (hu : p ≤ 33)
    (hg : 0 ≤ g) : Covered p g := by
  obtain rfl|rfl|rfl|rfl : p=30 ∨ p=31 ∨ p=32 ∨ p=33 := by omega
  · exact from_zero 30 [⟨1,1,338⟩,⟨2,1,471⟩,⟨1,0,421⟩] hg (by decide +kernel)
  · exact from_zero 31 [⟨1,1,347⟩,⟨2,1,485⟩,⟨1,0,432⟩] hg (by decide +kernel)
  · exact from_zero 32 [⟨1,1,357⟩,⟨2,1,499⟩,⟨1,0,443⟩] hg (by decide +kernel)
  · exact from_zero 33 [⟨1,1,367⟩,⟨2,1,513⟩,⟨1,0,454⟩] hg (by decide +kernel)

end Packed
end Patterns.Weighted.AxisFlow
