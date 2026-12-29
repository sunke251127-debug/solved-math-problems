import Patterns.AxisFlowFibreDefect

/-!
# Endpoint bounds for both parities

Iterate the two-step estimate. It applies to every nonnegative
boundary coefficient for which the fixed-degree order was obtained.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

variable (m p s n) (hr : RegularPairs p m.z)
include hr

theorem defect_even (i a : ℕ) (hi : 2*i ≤ s+1) :
    m.z^(2*i)*row m p s n 0 (a+p*i)*endpoint m p s n (a+p*i) ≤
    defect m p s n (2*i) a := by
  induction i generalizing a with
  | zero => simpa using defect_zero m p s n hr a
  | succ i ih =>
    rw [Nat.mul_succ] at hi ⊢
    refine le_trans ?_ (defect_step m p s n hr _ _ hi)
    rw [Nat.mul_succ p i,show a+(p*i+p)=a+p+p*i by omega,pow_add]
    linarith only [mul_le_mul_of_nonneg_left (ih (a+p) (by omega)) (sq_nonneg m.z)]

theorem defect_odd (i a : ℕ) (hi : 2*i+1 ≤ s+1) :
    -m.z^(2*i+1)*row m p s n 0 (a+p*i+p)*endpoint m p s n (a+p*i) ≤
    defect m p s n (2*i+1) a := by
  induction i generalizing a with
  | zero => simpa using defect_one m p s n hr a
  | succ i ih =>
    rw [Nat.mul_succ,show 2*i+2+1=2*i+1+2 by omega] at hi ⊢
    refine le_trans ?_ (defect_step m p s n hr _ _ hi)
    rw [Nat.mul_succ p i,show a+(p*i+p)=a+p+p*i by omega,pow_add _ (2*i+1)]
    linarith only [mul_le_mul_of_nonneg_left (ih (a+p) (by omega)) (sq_nonneg m.z)]

end Fibre

end Patterns.Weighted.AxisFlow
