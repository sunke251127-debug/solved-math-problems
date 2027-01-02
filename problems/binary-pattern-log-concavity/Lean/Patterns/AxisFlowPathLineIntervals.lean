import Patterns.AxisFlowPathLineTable

/-!
# Four ranges of the activity

The paired parameters permit weights up to 28/5 at width four and 5 at width five.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer PathSpectrum RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve
variable {e : Bool} {c : Center}

namespace PathLine

theorem four_low (hz : 0 ≤ z) (hu : z ≤ 4) : Table 4 z false 1 := by
  refine table_of_grid (u:=4) (v:=12) (w:=10) hz (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_ ?_ ?_ RowGrid.short_valid
    PathGrid.four_three PathGrid.four_low
  all_goals push_cast; linarith only [hu]

theorem four_high (hz : 0 ≤ z) (hu : z ≤ 28/5) : Table 4 z true 0 := by
  refine table_of_grid (u:=6) (v:=12) (w:=14) hz (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_ ?_ ?_ PathGrid.four_two
    PathGrid.four_three PathGrid.four_high
  · norm_num; linarith only [hu]
  · norm_num; linarith only [hu]
  · norm_num; linarith only [hu]

theorem five_low (hz : 0 ≤ z) (hu : z ≤ 3) : Table 5 z false 1 := by
  refine table_of_grid (u:=3) (v:=10) (w:=13) hz (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_ ?_ ?_ PathGrid.five_short
    PathGrid.five_three PathGrid.five
  all_goals push_cast; linarith only [hu]

theorem five_high (hz : 0 ≤ z) (hu : z ≤ 5) : Table 5 z false 2 := by
  refine table_of_grid (u:=5) (v:=10) (w:=13) hz (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_ ?_ ?_ PathGrid.five_two
    PathGrid.five_three PathGrid.five
  all_goals push_cast; linarith only [hu]

end PathLine

end Patterns.Weighted.AxisFlow
