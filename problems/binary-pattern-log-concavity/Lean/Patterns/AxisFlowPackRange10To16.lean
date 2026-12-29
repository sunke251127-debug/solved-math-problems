import Patterns.AxisFlowPackChain

/-!
# Compact determinant at widths 10 to 16

The triples list successive right endpoints and digit sizes.
Each chain is evaluated in the kernel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem widths10_16 {p : ℕ} {g : ℝ} (hp : 10 ≤ p) (hu : p ≤ 16)
    (hg : 0 ≤ g) : Covered p g := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl : p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 ∨ p=16 := by omega
  · exact from_zero 10 [⟨1,0,131⟩] hg (by decide +kernel)
  · exact from_zero 11 [⟨1,0,135⟩] hg (by decide +kernel)
  · exact from_zero 12 [⟨1,0,138⟩] hg (by decide +kernel)
  · exact from_zero 13 [⟨1,0,141⟩] hg (by decide +kernel)
  · exact from_zero 14 [⟨1,0,145⟩] hg (by decide +kernel)
  · exact from_zero 15 [⟨1,0,148⟩] hg (by decide +kernel)
  · exact from_zero 16 [⟨1,0,152⟩] hg (by decide +kernel)

end Packed
end Patterns.Weighted.AxisFlow
