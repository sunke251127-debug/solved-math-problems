import Patterns.AxisFlowPivotEarly
import Patterns.AxisFlowTransportWindowGeom

/-!
# A tangent estimate for the geometric sum

After division by the largest power each summand is convex.
The homogeneous version below includes zero and needs no
differentiation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WindowSlope

def tilt (m : ℕ) (A : ℝ) :=
  ∑ i ∈ range (m+1), ((i:ℝ)+1)*((m:ℝ)-i)*A^i

theorem support (ha : 0 ≤ A) (hx : 0 ≤ x) (d : ℕ) :
    x^d*(A+d*(A-x)) ≤ A^(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ,pow_succ x,pow_succ A (d+1)]
    linarith only [mul_le_mul_of_nonneg_right ih ha,
      mul_nonneg (show 0 ≤ x^d*((d:ℝ)+1) by positivity) (sq_nonneg (A-x))]

theorem term (ha : 0 ≤ A) (hx : 0 ≤ x) (hi : i ≤ m) :
    x^m*((A*((i:ℝ)+1)*A^i)+(A-x)*(((i:ℝ)+1)*((m:ℝ)-i)*A^i)) ≤
      A^(m+1)*(((i:ℝ)+1)*x^i) := by
  have hh := mul_le_mul_of_nonneg_right (support ha hx (m-i))
    (show 0 ≤ ((i:ℝ)+1)*x^i*A^i by positivity)
  rw [Nat.cast_sub hi] at hh
  rw [show x^m=x^(m-i)*x^i by rw [← pow_add,Nat.sub_add_cancel hi],
    show A^(m+1)=A^(m-i+1)*A^i by rw [← pow_add,show m-i+1+i=m+1 by omega]]
  linarith only [hh]

theorem tangent (ha : 0 ≤ A) (hx : 0 ≤ x) (m : ℕ) :
    x^m*(A*windowGeometric (m+1) A+(A-x)*tilt m A) ≤
      A^(m+1)*windowGeometric (m+1) x := by
  unfold windowGeometric tilt
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc A]
  exact term ha hx (by simpa using mem_range.mp hi)

end WindowSlope

end Patterns.Weighted.AxisFlow
