import Patterns.AxisFlowRowPool
import Patterns.AxisFlowRowParameters

/-!
# A common parameter per slot

The same integer bounds the activity and the prefix
parameter per slot. The two-slot and three-slot cases
use small spectral weights. A four-slot block accepts
any two of the original spectral weights.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

structure RateTable (b : ℕ) : Prop where
  lower : 2 ≤ b
  two : LagGrid.Valid 2 (2*b) (Grid.two 0 b)
  three : LagGrid.Valid 3 (3*b) (Grid.two 0 (2*b))
  four : LagGrid.Valid 4 (4*b) (endpoints (4*b))

def AtRate (b p : ℕ) (z : ℝ) : Prop :=
  ∀ i, Smooth (unmarked p z i) ∧ Condition (b*i) (unmarked p z i)

theorem AtRate.smooth (h : AtRate b p z) : Fibre.SmoothPath p z := fun i => (h i).1

theorem RateTable.small (ht : RateTable b) (hp : 5 ≤ p)
    (hx : 0 ≤ x) (hu : x ≤ (b:ℝ)) :
    Kernel (pair p x) ∧ Condition (2*b) (pair p x) := by
  have hd := ht.lower
  exact adjacent_ready (by decide) hp ht.two
    (two_plain (by omega) hx (by exact_mod_cast hu))

theorem RateTable.triple (ht : RateTable b) (hp : 5 ≤ p)
    (hx : 0 ≤ x) (hu : x ≤ 2*(b:ℝ)) :
    Kernel (Avoid.step p ⊛ pair p x) ∧ Condition (3*b) (Avoid.step p ⊛ pair p x) := by
  have hd := ht.lower
  exact adjacent_ready (by decide) hp ht.three
    (triple_between _ (by omega) hx (by push_cast; exact hu))

theorem RateTable.square (ht : RateTable b) (hp : 5 ≤ p)
    (hx : 0 ≤ x) (hu : x ≤ 4*(b:ℝ)) (hy : 0 ≤ y) (hv : y ≤ 4*(b:ℝ)) :
    Kernel (pair p x ⊛ pair p y) ∧ Condition (4*b) (pair p x ⊛ pair p y) := by
  have hd := ht.lower
  exact adjacent_ready (by decide) hp ht.four
    (square_between _ (by omega) hx (by push_cast; exact hu) hy (by push_cast; exact hv))

end RowNewton

end Patterns.Weighted.AxisFlow
