import Patterns.AxisFlowHighDifferences

/-!
# Summing the cubic over all single-step delays

The discrete antiderivative avoids any enumeration
of widths. The two identities show explicitly how
the third-order term depends on the parity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

def highPrimitive (A B C D t : ℝ) :=
  A*t-t*(t+1)/2*B+t*(t+1)*(t-1)/6*C-t*(t+1)*(t-1)*(t-2)/24*D

theorem high_sum (p : ℕ) (A B C D w : ℝ) :
    ∑ i ∈ range p, highCubic A B C D ((i:ℝ)+1-w) =
      highPrimitive A B C D ((p:ℝ)-w)-highPrimitive A B C D (-w) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    unfold highCubic highPrimitive
    ring

theorem high_sum_even (p : ℕ) (A B C D : ℝ) :
    ∑ i ∈ range p, highCubic A B C D ((i:ℝ)+1-(p:ℝ)/2) =
      (p:ℝ)*(A-B/2+((p:ℝ)^2-4)/24*C+((p:ℝ)^2-4)/48*D) := by
  rw [high_sum]
  unfold highPrimitive
  ring

theorem high_sum_odd (p : ℕ) (A B C D : ℝ) :
    ∑ i ∈ range p, highCubic A B C D ((i:ℝ)+1-((p:ℝ)-1)/2) =
      (p:ℝ)*(A-B+((p:ℝ)^2-1)/24*C) := by
  rw [high_sum]
  unfold highPrimitive
  ring

end Patterns.Weighted.AxisFlow
