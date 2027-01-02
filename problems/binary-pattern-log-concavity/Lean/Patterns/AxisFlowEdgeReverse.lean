import Patterns.AxisFlowShortUnit

/-!
# Using the complementary binomial index

Near the shortest admissible length, the complementary
index can be much smaller than the actual score. The
same four-step minor then has a larger relative margin.
The two smallest indices need no exceptional cases.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {P K p n k j d i a l : ℕ} {c : Center} {x y z w u v b e t : ℝ}

theorem edge_fraction (hx : 0 ≤ x) (hy : 3 ≤ y) (hu : x ≤ y) :
    (2*y+2)*((x+1)*(x+2)) ≤ (2*y-1)*((x+3)*(x+4)) := by
  linarith only [hy,hu,sq_nonneg x,mul_nonneg hx (sub_nonneg.mpr hu)]

theorem reverse_index (h : j ≤ n) : shifted n j 0 = shifted n (n-j) 0 := by
  simp only [shifted,Nat.zero_le,if_true,Nat.sub_zero]
  rw [Nat.choose_symm h]

theorem edge_minor (hd : 3 ≤ d) (hj : j ≤ d) (n : ℕ) :
    (2*(d:ℝ)+2)*(shifted n j 0*shifted n (j+4) 0) ≤
    (2*(d:ℝ)-1)*shifted n (j+2) 0^2 := by
  have ht := edge_fraction (Nat.cast_nonneg (α:=ℝ) j)
    (show (3:ℝ) ≤ d by exact_mod_cast hd) (Nat.cast_le.mpr hj)
  apply le_of_mul_le_mul_left _ (show 0 < ((j:ℝ)+3)*(j+4) by positivity)
  linarith only [mul_le_mul_of_nonneg_left (short_minor n j)
      (show 0 ≤ 2*(d:ℝ)+2 by positivity),
    mul_le_mul_of_nonneg_right ht (sq_nonneg (shifted n (j+2) 0))]

theorem reverse_minor (hd : 3 ≤ d) (hj : j+4 ≤ n) (hn : n ≤ j+4+d) :
    (2*(d:ℝ)+2)*(shifted n j 0*shifted n (j+4) 0) ≤
    (2*(d:ℝ)-1)*shifted n (j+2) 0^2 := by
  let i := n-(j+4)
  rw [reverse_index (by omega : j ≤ n),reverse_index hj,
    reverse_index (by omega : j+2 ≤ n),
    show n-j=i+4 by omega,show n-(j+2)=i+2 by omega,
    mul_comm (shifted n (i+4) 0)]
  exact edge_minor hd (show i ≤ d by omega) n

end Patterns.Weighted.AxisFlow
