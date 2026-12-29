import Patterns.AxisFlowLagFourHigh
import Patterns.AxisFlowRowRatePath

/-!
# Two certified rates for every width from five

The six pairs of inequalities supply a full path
comparison at rate two up to weight two, and at rate
four up to weight four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem table_two : RateTable 2 :=
  ⟨le_rfl,LagGrid.low_pair_valid,LagGrid.low_triple_valid,LagGrid.low_square_valid⟩

theorem table_four : RateTable 4 :=
  ⟨by decide,LagGrid.high_pair_valid,LagGrid.high_triple_valid,LagGrid.high_square_valid⟩

theorem rate_two (hp : 5 ≤ p) (hz : 0 ≤ z) (hu : z ≤ 2) : AtRate 2 p z :=
  table_two.all hp hz (by simpa using hu)

theorem rate_four (hp : 5 ≤ p) (hz : 0 ≤ z) (hu : z ≤ 4) : AtRate 4 p z :=
  table_four.all hp hz (by simpa using hu)

end RowNewton

end Patterns.Weighted.AxisFlow
