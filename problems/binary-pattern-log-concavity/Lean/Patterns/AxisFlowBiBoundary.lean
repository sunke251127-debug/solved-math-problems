import Patterns.AxisFlowBiExchange

/-!
# Both boundary copies on the same score row

The weight on the boundary may be any nonnegative real. The quadratic
part of the weight gives the common free-part diagonal. Only the
linear part mixes two different unmarked rows.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {Z z w b : ℝ} {v : Model Z} {i j n p : ℕ} {A B F G S : Series}
  {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def squareRow (v : Model Z) (i : ℕ) : Series := diagonal (tiles v 4 0 i)

def both (b : ℝ) : Series := scalar b^2*diagonal unitPart

theorem stable_both (hb : 0 ≤ b) : Stable (both b) :=
  ((Stable.const hb).pow 2).mul (stable_diagonal unit_kernel)

theorem square_row (v : Model Z) (i : ℕ) :
    squareRow v (i+1)=plainRow v.z (i+1)+scalar v.boundary*mixed v.z (i+1)+
      both v.boundary*plainRow v.z i := by
  rw [squareRow,boundary_tiling,mixed]
  simp only [plainRow,both,diagonal,along_add,up_add,along_scale,up_scale,along_conv,up_conv]
  ring

def contribution (v : Model Z) (i : ℕ) : Series :=
  alpha*squareRow v (i+2)+scalar v.z*beta*squareRow v (i+1)

def ordinary (z : ℝ) (i : ℕ) : Series :=
  alpha*plainRow z (i+1)+scalar z*beta*plainRow z i

theorem good_ordinary (hz : 0 ≤ z) (i : ℕ) : Good (ordinary z i) := by
  rw [ordinary,mul_assoc (scalar z) beta]
  exact (alpha_plain hz _).add (Good.left (Stable.const hz) (beta_plain hz _))

theorem contribution_split (v : Model Z) (i : ℕ) :
    contribution v i = ordinary v.z (i+1)+scalar v.boundary*exchange v.z (i+1)+
      both v.boundary*ordinary v.z i := by
  rw [contribution,square_row,square_row,exchange,ordinary,ordinary]
  ring

theorem weak_contribution (v : Model Z) (i : ℕ) : Weak (contribution v i) := by
  rw [contribution_split]
  exact ((good_ordinary v.hz _).weak.add
    (Weak.left (Stable.const v.hb) (weak_exchange v.hz _))).add
      (Weak.left (stable_both v.hb) (good_ordinary v.hz _).weak)

end Bi

end Patterns.Weighted.AxisFlow
