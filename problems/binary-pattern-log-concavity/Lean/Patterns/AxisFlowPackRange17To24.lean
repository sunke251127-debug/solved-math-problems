import Patterns.AxisFlowPackChain

/-!
# Compact determinant at widths 17 to 24

The triples list successive right endpoints and digit sizes.
Each chain is evaluated in the kernel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem widths17_24 {p : ℕ} {g : ℝ} (hp : 17 ≤ p) (hu : p ≤ 24)
    (hg : 0 ≤ g) : Covered p g := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : p=17 ∨ p=18 ∨ p=19 ∨ p=20 ∨ p=21 ∨ p=22 ∨ p=23 ∨ p=24 := by omega
  · exact from_zero 17 [⟨1,1,211⟩,⟨1,0,230⟩] hg (by decide +kernel)
  · exact from_zero 18 [⟨1,1,221⟩,⟨1,0,238⟩] hg (by decide +kernel)
  · exact from_zero 19 [⟨1,1,231⟩,⟨1,0,246⟩] hg (by decide +kernel)
  · exact from_zero 20 [⟨1,1,240⟩,⟨1,0,254⟩] hg (by decide +kernel)
  · exact from_zero 21 [⟨1,1,250⟩,⟨1,0,262⟩] hg (by decide +kernel)
  · exact from_zero 22 [⟨1,1,260⟩,⟨1,0,270⟩] hg (by decide +kernel)
  · exact from_zero 23 [⟨1,1,270⟩,⟨1,0,278⟩] hg (by decide +kernel)
  · exact from_zero 24 [⟨1,1,279⟩,⟨1,0,287⟩] hg (by decide +kernel)

end Packed
end Patterns.Weighted.AxisFlow
