import Patterns.RatioSupport
import Patterns.RatioLeading

/-!
# Three leading terms of an odd row and its neighbors

Write d for the nonnegative length remaining after the maximum
number of dimers on the right. No estimate on the word length
is needed besides this support condition.
-/

noncomputable section
namespace Patterns.Weighted.Ratio
open Axis Joint Finset

variable (c : Center) {m s d : ℕ}

theorem right_entry (hr : c.k+rowShift c = 2*m+1) :
    entryAt c 0 (c.k+1) =
      shifted c.n (c.k+degreeShift c+1) (offset c+(m+1)*c.p) := by
  rw [entryAt,show c.k+1+rowShift c = 2*(m+1) by omega,even_top,
    show c.k+1+degreeShift c = c.k+degreeShift c+1 by omega]

theorem three (hr : c.k+rowShift c = 2*m+1) (hs : c.k+degreeShift c = s)
    (hn : c.n = offset c+(m+1)*c.p+s+1+d) :
    entryAt c 0 (c.k-1) = ((d+c.p+s+1).choose (s-1):ℝ) ∧
    entryAt c 0 c.k =
      middle d c.p s m (boundary c * shifted c.n s (offset c+m*c.p)) ∧
    entryAt c 0 (c.k+1) = ((d+s+1).choose (s+1):ℝ) := by
  have hk := c.hk
  have ha : c.n = offset c+m*c.p+(d+c.p+s+1) := by
    rw [hn,Nat.add_mul,one_mul]
    omega
  refine ⟨?_,?_,?_⟩
  · rw [entryAt,show c.k-1+rowShift c = 2*m by omega,even_top,
      show c.k-1+degreeShift c = s-1 by omega,shifted,if_pos (by omega),
      show c.n-(offset c+m*c.p) = d+c.p+s+1 by omega]
  · rw [entryAt,hr,hs,odd_top,middle]
    congr 2
    refine sum_congr rfl ?_
    intro i hi
    have := mem_range.mp hi
    rw [shifted,if_pos (by omega),
      show c.n-(offset c+m*c.p+i+1) = d+c.p+s+1-(i+1) by omega]
  rw [right_entry c hr,hs,shifted,if_pos (by omega),
    show c.n-(offset c+(m+1)*c.p) = d+s+1 by omega]

theorem odd_scaled (hr : c.k+rowShift c = 2*m+1) :
    extended c 0 =
      -(((c.k:ℝ)+1)*entryAt c 0 (c.k-1)*entryAt c 0 (c.k+1)/entryAt c 0 c.k^2) := by
  rw [extended,Ray.factor,if_neg (by omega),mul_zero,zero_sub,mul_one]

theorem even_scaled (hr : (c.k+rowShift c)%2 = 0) : extended c 0 = 0 := by
  simp [extended,Ray.factor,hr]

end Patterns.Weighted.Ratio
