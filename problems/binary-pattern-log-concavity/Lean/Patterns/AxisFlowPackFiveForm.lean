import Patterns.AxisFlowPackVariables

/-!
# The polynomial for the shorter width-five comparison

After clearing denominators the required sign reduces to a
polynomial in the unused slots, smaller hit count, hit difference,
residual length and a score offset e. The flag selects whether to
use growth on the first d−1 steps. The formula is shared by the
real inequality and its integer certificates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace FiveCheck
open Packed

variable {e : ℕ}

def form {α : Type} [Add α] [Mul α] [Sub α] [∀ n, OfNat α n]
    (bonus : Bool) (q j d t e : α) : α :=
  let s := q+2*(j+d)-1+e
  let X := s+q
  let A := (t+1)*(t+2)
  let V := (t+3*d)*(t+3*d+1)
  let p := 2500*A*(t+3)+500*(5*X-t)*(t+2)*(t+3)+50*(5*X-t)*(5*X-6-t)*(t+3)+
    (5*X-t)*(5*X-6-t)*(10*X-26-3*t)
  let h := 2*j+d
  let U := 2*t+3*d
  let N := q*(3*s+6)*V
  let B := (q+d)*(3*s+5)
  let Z := 3*(s+2-j)*(q+1)*(q+2)*(t+3)
  let N := if bonus then N*(5*s) else N
  let B := if bonus then B*(5*s+7*(d-1)) else B
  let diff := N-B*A
  let lhs := 250*(2*U+337)*(diff*diff)*s*Z
  let rhs := (2*U+288)*d*d*N*B
  let core := rhs*(s+2)*(q+j+d+1)*p-lhs
  core*h*(U+34)+rhs*250*Z*A*(14*s-2*(U+34))

def covers (e : ℕ) (x y z t : ℝ) : Prop :=
  0 ≤ form false (1+x) y (1+z) t e ∨
    2*t+4*z ≤ x+2*y ∧ 0 ≤ form true (1+x) y (1+z) t e

theorem four_offsets (p : ℕ → Term) {x : FourVars} (he : e ≤ 3) (hx : 0 ≤ x)
    (h₀ : (p 0).verified 120) (h₁ : (p 1).verified 120)
    (h₂ : (p 2).verified 120) (h₃ : (p 3).verified 120) :
    0 ≤ (p e).value x := by
  refine Term.nonneg (p e) (k:=120) ?_ hx
  rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega) with rfl|rfl|rfl|rfl <;> assumption

end FiveCheck
end Patterns.Weighted.AxisFlow
