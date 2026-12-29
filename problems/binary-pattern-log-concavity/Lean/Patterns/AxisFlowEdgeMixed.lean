import Patterns.AxisFlowEdgeParity

/-!
# Quantitative two-step log-concavity

Use the two parity subsequences of the
coefficients of exp(y t + x t²). The lower
bound on the minor is uniform in both rates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset Conv Length

variable {P K J p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R A B C : ℝ} {f g : Coeffs}

def edgeMixed (x y : ℝ) (j : ℕ) := edgePair x y (j%2) (j/2)

theorem mixed_eq (x y : ℝ) (j : ℕ) :
    edgeMixed x y j = ∑ i ∈ range (j/2+1), poissonTerm x i*poissonTerm y (j-2*i) := by
  rw [edgeMixed,edgePair,Length.comm,convolve]
  apply sum_congr rfl
  intro i hi
  have hh := mem_range.mp hi
  rw [edgeParity,show 2*(j/2-i)+j%2=j-2*i by omega]

theorem mixed_nn (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) : 0 ≤ edgeMixed x y j := by
  rw [mixed_eq]
  exact sum_nonneg fun i _ => mul_nonneg (poisson_nn hx i) (poisson_nn hy _)

theorem mixed_minor (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 8 ≤ d) (hj : j ≤ d) :
    (2*(d:ℝ)+2)*(edgeMixed x y (j+4)*edgeMixed x y j) ≤
      (2*(d:ℝ)-1)*edgeMixed x y (j+2)^2 := by
  have hh : ((↑(j/2):ℝ)+2)*(edgeMixed x y (j+4)*edgeMixed x y j) ≤
      ((↑(j/2):ℝ)+1)*edgeMixed x y (j+2)^2 := by
    rw [edgeMixed,edgeMixed,edgeMixed,show (j+4)%2=j%2 by omega,show (j+2)%2=j%2 by omega,
      show (j+4)/2=j/2+2 by omega,show (j+2)/2=j/2+1 by omega]
    exact parity_minor hx hy (by omega) _
  have ht : 3*(↑(j/2):ℝ)+6 ≤ 2*(d:ℝ)+2 := by
    exact_mod_cast (show 3*(j/2)+6 ≤ 2*d+2 by omega)
  apply le_of_mul_le_mul_left _ (show 0 < (↑(j/2):ℝ)+2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(d:ℝ)+2 by positivity),
    mul_le_mul_of_nonneg_right ht (sq_nonneg (edgeMixed x y (j+2)))]

end Patterns.Weighted.AxisFlow
