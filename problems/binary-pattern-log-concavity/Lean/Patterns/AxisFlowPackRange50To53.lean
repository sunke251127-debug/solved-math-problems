import Patterns.AxisFlowPackChain

/-!
# Compact determinant at widths 50 to 53

The triples list successive right endpoints and digit sizes.
Each chain is evaluated in the kernel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem widths50_53 {p : ℕ} {g : ℝ} (hp : 50 ≤ p) (hu : p ≤ 53)
    (hg : 0 ≤ g) : Covered p g := by
  obtain rfl|rfl|rfl|rfl : p=50 ∨ p=51 ∨ p=52 ∨ p=53 := by omega
  · exact from_zero 50 [⟨3,1,752⟩,⟨1,0,751⟩] hg (by decide +kernel)
  · exact from_zero 51 [⟨3,1,766⟩,⟨4,1,1027⟩,⟨1,0,849⟩] hg (by decide +kernel)
  · exact from_zero 52 [⟨3,1,780⟩,⟨7,2,1213⟩,⟨4,1,1247⟩,⟨1,0,864⟩] hg (by decide +kernel)
  · exact from_zero 53 [⟨3,1,794⟩,⟨10,3,1360⟩,⟨7,2,1480⟩,⟨4,1,1270⟩,⟨1,0,879⟩] hg (by decide +kernel)

end Packed
end Patterns.Weighted.AxisFlow
