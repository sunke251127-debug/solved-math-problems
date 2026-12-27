import Patterns.AxisFlowShortBinomial

/-!
# A margin beyond gap one

The unweighted binomial minor saves at least three
halves in the normalized gap. Four copies of the row
error still leave the gap strictly above one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Space Finset

variable {p s n r d a b i j t k l m : ℕ} {x y q z E L U : ℝ}

theorem short_fraction (hj : 2 ≤ x) (hu : x ≤ 2*y-1) :
    (2*y+2)*((x+1)*(x+2)) ≤ (2*y-1)*((x+3)*(x+4)) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 4*x+10 by linarith only [hj]),
    mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ x+3 by linarith only [hj])]

theorem short_margin (n : ℕ) (hj : 2 ≤ j) (hu : j+1 ≤ 2*k) :
    (2*(k:ℝ)+2)*(shifted n j 0*shifted n (j+4) 0) ≤
      (2*(k:ℝ)-1)*shifted n (j+2) 0^2 := by
  have ht := short_fraction (show (2:ℝ) ≤ j by exact_mod_cast hj)
    (show (j:ℝ) ≤ 2*k-1 by rw [le_sub_iff_add_le]; exact_mod_cast hu)
  apply le_of_mul_le_mul_left _ (show 0 < ((j:ℝ)+3)*(j+4) by positivity)
  linarith only [mul_le_mul_of_nonneg_left (short_minor n j)
      (show 0 ≤ 2*(k:ℝ)+2 by positivity),
    mul_le_mul_of_nonneg_right ht (sq_nonneg (shifted n (j+2) 0))]

theorem short_fourth (hk : 1 ≤ y) (he : 0 ≤ E) (ha : 16*(y+2)*E ≤ 1) :
    0 < 1-E ∧ 2*y-1 < 2*y*(1-E)^4 := by
  have ht := mul_le_mul_of_nonneg_right hk he
  have hv : 1-4*E ≤ (1-E)^4 := by
    linarith only [mul_nonneg (sq_nonneg E) (show 0 ≤ (E-2)^2+2 by positivity)]
  exact ⟨by linarith only [ht,ha,he],
    by linarith only [ha,he,mul_le_mul_of_nonneg_left hv (show 0 ≤ y by linarith only [hk])]⟩

end Patterns.Weighted.AxisFlow
