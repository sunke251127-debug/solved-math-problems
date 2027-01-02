import Patterns.AxisFlowPackChain

/-!
# Compact determinant at widths 34 to 40

The triples list successive right endpoints and digit sizes.
Each chain is evaluated in the kernel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem widths34_40 {p : ℕ} {g : ℝ} (hp : 34 ≤ p) (hu : p ≤ 40)
    (hg : 0 ≤ g) : Covered p g := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl : p=34 ∨ p=35 ∨ p=36 ∨ p=37 ∨ p=38 ∨ p=39 ∨ p=40 := by omega
  · exact from_zero 34 [⟨2,1,461⟩,⟨1,0,465⟩] hg (by decide +kernel)
  · exact from_zero 35 [⟨2,1,473⟩,⟨1,0,477⟩] hg (by decide +kernel)
  · exact from_zero 36 [⟨2,1,485⟩,⟨1,0,488⟩] hg (by decide +kernel)
  · exact from_zero 37 [⟨2,1,498⟩,⟨1,0,499⟩] hg (by decide +kernel)
  · exact from_zero 38 [⟨2,1,510⟩,⟨1,0,511⟩] hg (by decide +kernel)
  · exact from_zero 39 [⟨2,1,522⟩,⟨1,0,522⟩] hg (by decide +kernel)
  · exact from_zero 40 [⟨2,1,534⟩,⟨1,0,534⟩] hg (by decide +kernel)

end Packed
end Patterns.Weighted.AxisFlow
