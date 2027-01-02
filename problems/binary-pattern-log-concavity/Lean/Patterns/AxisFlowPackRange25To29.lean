import Patterns.AxisFlowPackChain

/-!
# Compact determinant at widths 25 to 29

The triples list successive right endpoints and digit sizes.
Each chain is evaluated in the kernel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem widths25_29 {p : ℕ} {g : ℝ} (hp : 25 ≤ p) (hu : p ≤ 29)
    (hg : 0 ≤ g) : Covered p g := by
  obtain rfl|rfl|rfl|rfl|rfl : p=25 ∨ p=26 ∨ p=27 ∨ p=28 ∨ p=29 := by omega
  · exact from_zero 25 [⟨1,1,289⟩,⟨2,1,404⟩,⟨1,0,366⟩] hg (by decide +kernel)
  · exact from_zero 26 [⟨1,1,299⟩,⟨2,1,417⟩,⟨1,0,377⟩] hg (by decide +kernel)
  · exact from_zero 27 [⟨1,1,309⟩,⟨2,1,430⟩,⟨1,0,388⟩] hg (by decide +kernel)
  · exact from_zero 28 [⟨1,1,318⟩,⟨2,1,444⟩,⟨1,0,399⟩] hg (by decide +kernel)
  · exact from_zero 29 [⟨1,1,328⟩,⟨2,1,457⟩,⟨1,0,410⟩] hg (by decide +kernel)

end Packed
end Patterns.Weighted.AxisFlow
