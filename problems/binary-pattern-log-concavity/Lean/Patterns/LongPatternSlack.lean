import Patterns.LongPatternRatio

/-!
# How much of the finite-length correction survives

Write d for the radius of the three relative errors after scaling
by n. If 0 ≤ α ≤ 1−4d, the two outer errors and the center error
together leave at least α/n of the column correction.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern

variable {n u d α x X : ℝ}

theorem Ratio.base_pos (h : Ratio n d x X) (hn : 0 < n) (hd : 0 ≤ d)
    (hx : 0 < x) : 0 < X :=
  pos_of_mul_pos_right ((mul_pos hn hx).trans_le h.upper) (by positivity)

theorem Ratio.nonnegative (h : Ratio n d x X) (hn : 0 < n) (hd : d ≤ n)
    (hX : 0 ≤ X) : 0 ≤ x :=
  nonneg_of_mul_nonneg_right ((mul_nonneg (sub_nonneg.mpr hd) hX).trans h.lower) hn

theorem slack (hn : 1 ≤ n) (hun : u ≤ n)
    (hd : 0 ≤ d) (ha : 0 ≤ α) (h : α ≤ 1-4*d) :
    (u-1)*(n+d)^2 ≤ (1-α/n)*(u*(n-d)^2) := by
  have hn' : 0 < n := by linarith only [hn]
  have hd' : d ≤ n := by linarith only [ha,h,hn]
  have hbound : u*(n-d)^2 ≤ n*n^2 := by
    gcongr <;> linarith
  have he : α/n*(u*(n-d)^2) ≤ α*n^2 := calc
    _ ≤ α/n*(n*n^2) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by field_simp
  linarith only [he,mul_le_mul_of_nonneg_right h (sq_nonneg n),
    mul_le_mul_of_nonneg_left hun (show 0 ≤ d*n by positivity),
    mul_nonneg hd hn'.le,sq_nonneg d]

end Patterns.Weighted.LongPattern
