import Patterns.AxisFlowPackChain

/-!
# Compact determinant at widths 3 to 9

The triples list successive right endpoints and digit sizes.
Each chain is evaluated in the kernel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem widths3_9 {p : ℕ} {g : ℝ} (hp : 3 ≤ p) (hu : p ≤ 9)
    (hg : 0 ≤ g) : Covered p g := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl : p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by omega
  · exact from_zero 3 [⟨1,0,106⟩] hg (by decide +kernel)
  · exact from_zero 4 [⟨1,0,110⟩] hg (by decide +kernel)
  · exact from_zero 5 [⟨1,0,113⟩] hg (by decide +kernel)
  · exact from_zero 6 [⟨1,0,117⟩] hg (by decide +kernel)
  · exact from_zero 7 [⟨1,0,121⟩] hg (by decide +kernel)
  · exact from_zero 8 [⟨1,0,124⟩] hg (by decide +kernel)
  · exact from_zero 9 [⟨1,0,128⟩] hg (by decide +kernel)

end Packed
end Patterns.Weighted.AxisFlow
