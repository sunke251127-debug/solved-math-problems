import Patterns.BulkLog

/-! The first three positive corrections to the logarithm.
The arithmetic inequalities use only the lower bound Y ≥ 11.65 + 26s. -/

noncomputable section
namespace Patterns.Density.Barrier

variable {Y s : ℝ}

private lemma first (h : 11.65 + 26*s ≤ Y) (hs : 0 < s) :
    44.5 + 250*s + 330*s^2 ≤ Y^2/2 - 2*Y := by
  have ht : 0 ≤ Y - 11.65 - 26*s := by linarith
  linarith only [mul_nonneg ht (show 0 ≤ Y + 11.65 + 26*s - 4 by linarith),hs,sq_nonneg s]

private lemma second (h : 11.65 + 26*s ≤ Y) (hs : 0 < s) :
    390 + 2900*s ≤ Y^3/3 - Y^2 := by
  have ht := mul_nonneg (sq_nonneg (Y-11.65)) (show 0 ≤ Y/3+2*11.65/3-1 by linarith)
  linarith only [ht,h,hs]

private lemma third (h : 11.65 + 26*s ≤ Y) (hs : 0 < s) :
    3500 ≤ Y^4/4 - 2*Y^3/3 := by
  have hl : 11.65 ≤ Y := by linarith
  have ht := mul_le_mul (pow_le_pow_left₀ (by norm_num) hl 3)
    (show 11.65/4-2/3 ≤ Y/4-2/3 by linarith) (by norm_num)
    (by have : 0 < Y := by linarith
        positivity)
  linarith only [ht]

theorem charge_lower (h : 11.65 + 26*s ≤ Y) (hs : 0 < s) :
    Y + 44.5*s + 640*s^2 + 6700*s^3 ≤ charge Y s := by
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right (first h hs) hs.le,
    mul_le_mul_of_nonneg_right (second h hs) (sq_nonneg s),
    mul_le_mul_of_nonneg_right (third h hs) (pow_pos hs 3).le,pow_pos hs 3]

end Patterns.Density.Barrier
