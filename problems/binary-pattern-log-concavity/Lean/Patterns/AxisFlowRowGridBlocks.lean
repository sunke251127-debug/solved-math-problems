import Patterns.AxisFlowRowGridInterpolate

/-!
# Kernels and prefix inequalities at width four

The short block is needed for one small spectral
parameter. The longer blocks allow the full range.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

def Block (t : ℕ) (F : Coeffs) : Prop := Kernel F ∧ Condition t F

theorem cone_block {us : List Grid.Corner} (hh : 1 ≤ h)
    (ok : RowGrid.Valid p h s us) (hf : Cone p h h us F) : Block s F :=
  ⟨cone_kernel hh ok hf,cone_condition hh ok hf⟩

theorem short_block (hx : 0 ≤ x) (hu : x ≤ 4) : Block 3 (pair 4 x) :=
  cone_block (by decide : 1 ≤ 2) RowGrid.short_valid
    (two_plain (by decide : (0:ℤ) < 4) hx (by norm_num; exact hu))

theorem triple_block (hx : 0 ≤ x) (hu : x ≤ 13) :
    Block 5 (Avoid.step 4 ⊛ pair 4 x) :=
  cone_block (by decide : 1 ≤ 3) RowGrid.triple_valid (triple_cone _ hx hu)

theorem square_block (hx : 0 ≤ x) (hu : x ≤ 13) (hy : 0 ≤ y) (hv : y ≤ 13) :
    Block 7 (pair 4 x ⊛ pair 4 y) :=
  cone_block (by decide : 1 ≤ 4) RowGrid.square_valid (square_cone _ hx hu hy hv)

end RowNewton

end Patterns.Weighted.AxisFlow
