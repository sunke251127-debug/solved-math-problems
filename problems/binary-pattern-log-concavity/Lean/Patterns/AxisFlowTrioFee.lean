import Patterns.AxisFlowTrioSquares

/-!
# A quadratic bound in the actual score

The odd row supplies at least (k+1)². The extra
multiplicities in the even row give a minimum of 32,
which also handles the smallest required score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv RowNewton

variable {p k r s i j n a b t u d K P : ℕ} {e : Bool} {Z z x y w A B C M L D : ℝ}
  {m : Model Z} {c : Center}

namespace Trio

def fee (k : ℕ) : ℝ := max 32 (((k:ℝ)+1)^2)

theorem fee_nn (k : ℕ) : 0 ≤ fee k := le_max_of_le_right (sq_nonneg _)

theorem fee_odd (hk : 4 ≤ k) (hr : k ≤ 2*i+1) : fee k ≤ 4*((i:ℝ)+1)^2 := by
  have hi : (2:ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
  have ht : (k:ℝ) ≤ 2*i+1 := by exact_mod_cast hr
  apply max_le
  · linarith only [hi,sq_nonneg ((i:ℝ)-2)]
  linarith only [pow_le_pow_left₀ (show 0 ≤ (k:ℝ)+1 by positivity)
    (show (k:ℝ)+1 ≤ 2*((i:ℝ)+1) by linarith) 2]

theorem fee_even (hk : 4 ≤ k) (hr : k ≤ 2*i+2) : fee k ≤ 8*((i:ℝ)+1)^2 := by
  have hi : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have ht : (k:ℝ) ≤ 2*i+2 := by exact_mod_cast hr
  apply max_le
  · linarith only [hi,sq_nonneg ((i:ℝ)-1)]
  linarith only [pow_le_pow_left₀ (show 0 ≤ (k:ℝ)+1 by positivity)
    (show (k:ℝ)+1 ≤ 2*(i:ℝ)+3 by linarith) 2,hi,sq_nonneg ((i:ℝ)-1)]

end Trio

end Patterns.Weighted.AxisFlow
