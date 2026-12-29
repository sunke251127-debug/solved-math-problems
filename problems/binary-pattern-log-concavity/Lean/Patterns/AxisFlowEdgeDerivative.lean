import Patterns.AxisFlowEdgeShift

/-!
# The derivative of a coefficient convolution

The first moment splits according to which
factor contributes the marked position.
For a Poisson factor the second summand
is a multiple of the original convolution.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset Conv Length

variable {P K J p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R A B C : ℝ} {f g : Coeffs}

def edgeDerivative (f : Coeffs) (i : ℕ) := ((i:ℝ)+1)*f (i+1)

theorem edge_leibniz (f g : Coeffs) (n : ℕ) :
    edgeDerivative (convolve f g) n =
      convolve (edgeDerivative f) g n+convolve f (edgeDerivative g) n := by
  have hl : (∑ i ∈ range (n+1+1), (i:ℝ)*(f i*g (n+1-i))) =
      convolve (edgeDerivative f) g n := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero,Nat.cast_succ,zero_mul,add_zero,Nat.add_sub_add_right,
      convolve,edgeDerivative,mul_assoc]
  have hr : (∑ i ∈ range (n+1+1), (↑(n+1-i):ℝ)*(f i*g (n+1-i))) =
      convolve f (edgeDerivative g) n := by
    rw [sum_range_succ,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero,convolve]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega,Nat.cast_succ,edgeDerivative,mul_left_comm]
  rw [← hl,← hr,← sum_add_distrib,edgeDerivative,convolve,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [← add_mul,Nat.cast_sub (by omega : i ≤ n+1),Nat.cast_succ]
  ring

theorem edge_poisson (f : Coeffs) (x : ℝ) (n : ℕ) :
    edgeDerivative (convolve f (poissonTerm x)) n =
      convolve (edgeDerivative f) (poissonTerm x) n+x*convolve f (poissonTerm x) n := by
  rw [edge_leibniz]
  congr 1
  simp only [convolve,edgeDerivative,poisson_step,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem edge_order (hx : 0 ≤ x) (h : Precedes (edgeDerivative f) f) :
    Precedes (edgeDerivative (convolve f (poissonTerm x))) (convolve f (poissonTerm x)) := by
  intro i j hij
  rw [edge_poisson,edge_poisson]
  linarith only [poisson_precedes hx h i j hij]

end Patterns.Weighted.AxisFlow
