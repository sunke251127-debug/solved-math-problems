import Patterns.AxisFlowEdgeDerivative

/-!
# Consecutive ratios in a fixed parity class

For either parity the factorial denominator
yields a linear factor times the derivative.
This proves the required likelihood-ratio
order even at activity zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset Conv Length

variable {P K J p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R A B C : ℝ} {f g : Coeffs}

def edgeParity (y : ℝ) (a i : ℕ) := poissonTerm y (2*i+a)

theorem parity_step (ha : a ≤ 1) (y : ℝ) (i : ℕ) :
    2*(2*(i:ℝ)+2*a+1)*edgeDerivative (edgeParity y a) i =
      y^2*edgeParity y a i := by
  unfold edgeDerivative edgeParity
  rw [show 2*(i+1)+a=2*i+a+2 by omega,← poisson_two]
  push_cast
  interval_cases a <;> norm_num <;> ring

theorem parity_order (hy : 0 ≤ y) (ha : a ≤ 1) :
    Precedes (edgeDerivative (edgeParity y a)) (edgeParity y a) := by
  intro i j hij
  have hv : 0 ≤ edgeDerivative (edgeParity y a) j :=
    mul_nonneg (by positivity : 0 ≤ (j:ℝ)+1) (poisson_nn hy _)
  have hl : 2*(2*(i:ℝ)+2*a+1) ≤ 2*(2*(j:ℝ)+2*a+1) := by
    linarith only [show (i:ℝ) ≤ j from Nat.cast_le.mpr hij]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(2*(i:ℝ)+2*a+1) by positivity)
  have hn : 0 ≤ edgeParity y a i := poisson_nn hy _
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg hv hn),
    congrArg (fun v => v*edgeParity y a j) (parity_step ha y i),
    congrArg (fun v => v*edgeParity y a i) (parity_step ha y j)]

def edgePair (x y : ℝ) (a : ℕ) := convolve (edgeParity y a) (poissonTerm x)

theorem parity_minor (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a ≤ 1) (i : ℕ) :
    ((i:ℝ)+2)*(edgePair x y a (i+2)*edgePair x y a i) ≤
      ((i:ℝ)+1)*edgePair x y a (i+1)^2 := by
  have hh := edge_order hx (parity_order hy ha) i (i+1) (by omega)
  rw [edgeDerivative,edgeDerivative,Nat.cast_succ] at hh
  unfold edgePair
  linarith only [hh]

end Patterns.Weighted.AxisFlow
