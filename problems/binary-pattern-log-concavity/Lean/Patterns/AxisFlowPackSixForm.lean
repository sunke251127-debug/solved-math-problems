import Patterns.AxisFlowSixEdgeEnds

/-!
# The polynomial for the width-six forward estimate

The numerator uses five consecutive terms with multiplicities
five through one. In the early range the loss is t/14 and each
step receives the extra growth factor. In the later range the
loss is 3t/20 and only the fraction (d−1)/d of the variance
correction is retained in this lower bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Packed



namespace SixCheck

def fiveNum {α : Type} [Add α] [Mul α] [Sub α] [∀ n, OfNat α n]
    (X t D l : α) : α :=
  let a := D*X+D*(t+1)-l*t
  let b := a*(D*X+D*(t+2)-l*(t+1))
  let c := b*(D*X+D*(t+3)-l*(t+2))
  let f := c*(D*X+D*(t+4)-l*(t+3))
  let u := 5*(D*(t+1))+4*a
  let v := u*(D*(t+2))+3*b
  let w := v*(D*(t+3))+2*c
  w*(D*(t+4))+f

def form {α : Type} [Add α] [Mul α] [Sub α] [∀ n, OfNat α n]
    (early : Bool) (q j d t e : α) : α :=
  let s := q+2*(j+d)-1+e
  let X := s+q
  let A := (t+1)*(t+2)
  let T := t+4*d
  let h := 2*j+d
  let U := t+2*d+31
  let G := (s+2-j)*(q+1)*(q+2)
  let D : α := if early then 14 else 20
  let num := fiveNum X t D (if early then 1 else 3)
  let Z := D*D*D*D*(t+3)*(t+4)
  let N := q*(3*s+6)*T*(T+1)
  let B := (q+d)*(3*s+5)
  let N := if early then N*(X-1+2*d) else N
  let B := if early then B*(X-1+3*d) else B
  let diff := N-B*A
  let main := 32*N*B*d*d*(s+2)*(q+j+d+1)*num*h*U
  let gain := 108*N*B*d*(if early then d else d-1)*G*(14*s-3*U)*A*Z
  main+gain-225*(diff*diff)*s*G*h*U*Z

def region (early : Bool) (e : ℕ) (x y z t : ℝ) : Prop :=
  0 ≤ form early (1+x) y (1+z) t e

end SixCheck

end Patterns.Weighted.AxisFlow
