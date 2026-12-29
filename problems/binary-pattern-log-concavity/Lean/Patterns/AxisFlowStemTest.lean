import Patterns.AxisFlowStemMarked

/-!
# Clearing the denominators at width one

For the two remaining parities write the lower bound on
the middle entry as L/D times its single endpoint term.
The variable w homogenizes the weight interval. Its fifth
power supplies a strictly positive remainder at w=1.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

def test {α : Type} [Add α] [Mul α] [Sub α] [∀ n, OfNat α n]
    (k s t z w L D : α) : α :=
  let q := (w+2*z)*(w+2*z)
  let A := 5*(k+1)*q
  let B := 4*(q*w-4*z*z*z)
  let H := (A*w-B)*(s+1)*(t+1)-A*w*s*t
  H*(t+1)*L*L-A*s*t*z*(s+t+1)*D*D-w*w*w*w*w

def oddTest {α : Type} [Add α] [Mul α] [Sub α] [∀ n, OfNat α n]
    (i s t z w : α) : α :=
  test (2*i+1) s t z w ((i+1)*z*(s+t)+4*t*w) (z*(s+t))

def evenTest {α : Type} [Add α] [Mul α] [Sub α] [∀ n, OfNat α n]
    (i k t z : α) : α :=
  test k k t z 1 (z+i+1) 1

end Stem

end Patterns.Weighted.AxisFlow
