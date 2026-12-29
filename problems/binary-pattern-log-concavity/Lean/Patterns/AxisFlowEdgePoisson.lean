import Patterns.AxisFlowEdgeReverse

/-!
# Second differences of a factorial model

These identities use unnormalised Poisson weights.
They require no division by the parameter, so the
case of a zero rate is included.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R : ℝ}

def poissonTerm (x : ℝ) (j : ℕ) := x^j/(j.factorial:ℝ)

theorem poisson_step (x : ℝ) (j : ℕ) :
    ((j:ℝ)+1)*poissonTerm x (j+1) = x*poissonTerm x j := by
  have hp : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [poissonTerm,poissonTerm,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp <;> ring

theorem poisson_two (x : ℝ) (j : ℕ) :
    ((j:ℝ)+1)*(j+2)*poissonTerm x (j+2) = x^2*poissonTerm x j := by
  have hh := poisson_step x (j+1)
  rw [Nat.cast_succ] at hh
  linear_combination ((j:ℝ)+1)*hh + x*poisson_step x j

theorem poisson_pair (x : ℝ) (j : ℕ) :
    ((j:ℝ)+3)*(j+4)*(poissonTerm x (j+4)*poissonTerm x j) =
      ((j:ℝ)+1)*(j+2)*poissonTerm x (j+2)^2 := by
  have hh := poisson_two x (j+2)
  rw [Nat.cast_add,Nat.cast_ofNat] at hh
  linear_combination poissonTerm x j*hh - poissonTerm x (j+2)*poisson_two x j

theorem poisson_minor (x : ℝ) (hd : 3 ≤ d) (hj : j ≤ d) :
    (2*(d:ℝ)+2)*(poissonTerm x (j+4)*poissonTerm x j) ≤
      (2*(d:ℝ)-1)*poissonTerm x (j+2)^2 := by
  have ht := edge_fraction (Nat.cast_nonneg (α:=ℝ) j)
    (show (3:ℝ) ≤ d by exact_mod_cast hd) (Nat.cast_le.mpr hj)
  apply le_of_mul_le_mul_left _ (show 0 < ((j:ℝ)+3)*(j+4) by positivity)
  linear_combination (2*(d:ℝ)+2)*poisson_pair x j +
    (poissonTerm x (j+2))^2*ht

end Patterns.Weighted.AxisFlow
