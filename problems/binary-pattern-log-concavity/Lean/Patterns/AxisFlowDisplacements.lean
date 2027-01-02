import Patterns.AxisFlowMidpoints

/-!
# The quadratic cost of the interior displacements

For shifts 1 through p−1 the reflection sends x to
p−x. Two neighboring integers u and v straddle p/2.
The product (u−x)(v−x) handles both parities.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p R n i j a b c s d u v h l t : ℕ}

theorem quadratic_sum (a b : ℝ) (n : ℕ) :
    12*(∑ t ∈ range n, (a-((t:ℝ)+1))*(b-((t:ℝ)+1))) =
    12*(n:ℝ)*a*b-6*(n:ℝ)*(n+1)*(a+b)+2*(n:ℝ)*(n+1)*(2*(n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring

theorem displacement_sum (hp : 4 ≤ p) (h : u+v=p) (hu : u ≤ v) (hv : v ≤ u+1) :
    (p:ℝ)*(p-1)*(p-3) ≤
    12*(∑ t ∈ range (p-1), ((u:ℝ)-(t+1))*((v:ℝ)-(t+1))) := by
  rw [quadratic_sum,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  have he : (u:ℝ)+v = p := by exact_mod_cast h
  have hm : (v:ℝ) ≤ u+1 := by exact_mod_cast hv
  have hl : (u:ℝ) ≤ v := by exact_mod_cast hu
  have hh : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hc : (p:ℝ)^2-1 ≤ 4*(u:ℝ)*v := by
    rw [← he]
    nlinarith only [mul_nonneg (show 0 ≤ (u:ℝ)+1-v by linarith)
      (show 0 ≤ (v:ℝ)+1-u by linarith)]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (p:ℝ)-1 by linarith),
    mul_nonneg (show 0 ≤ (p:ℝ)-1 by linarith) (show 0 ≤ (p:ℝ)-3 by linarith)]

end Patterns.Weighted.AxisFlow
