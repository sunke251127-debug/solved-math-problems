import Patterns.AxisFlowShortMargin

/-!
# Passing the row bounds to the original gap

After raising the common factor to the fourth power,
all inequalities can be combined by multiplication.
Only the original central count has to be positive.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

theorem short_combine {k E u v w A B C : ℝ}
    (hk : 1 ≤ k) (he : 0 ≤ E) (ha : 16*(k+2)*E ≤ 1)
    (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 ≤ w) (hb : 0 ≤ B)
    (hl : (1-E)*u ≤ A) (hm : (1-E)*B ≤ v) (hr : (1-E)*w ≤ C)
    (hd : (2*k+2)*(A*C) ≤ (2*k-1)*B^2) : 1 < (k+1)*(1-u*w/v^2) := by
  obtain ⟨hp,hs⟩ := short_fourth hk he ha
  have hn : 0 < k := by linarith only [hk]
  have h₁ := mul_le_mul hl hr (mul_nonneg hp.le hw) ((mul_nonneg hp.le hu).trans hl)
  have h₂ := mul_self_le_mul_self (mul_nonneg hp.le hb) hm
  have h₃ : (k+1)*(u*w) < k*v^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(1-E)^4 by positivity)
    linarith only [mul_lt_mul_of_pos_right hs (show 0 < v^2 by positivity),
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*k-1 by linarith only [hk]),
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (2*k+2)*(1-E)^2 by positivity),
      mul_le_mul_of_nonneg_left hd (sq_nonneg (1-E))]
  rw [mul_sub,mul_one,← mul_div_assoc,lt_sub_comm,div_lt_iff₀ (by positivity)]
  linarith only [h₃]

end Patterns.Weighted.AxisFlow
