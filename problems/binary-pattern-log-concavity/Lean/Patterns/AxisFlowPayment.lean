import Patterns.AxisFlowOrdinary

/-!
# A quadratic estimate after removing pairs of slots

For one and two removed pairs use the extra mixed bound.
For three or more the square alone is enough. The argument
uses the activity only through the inequality z ≥ 1.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {k b : ℕ} {X Y E z : ℝ}

theorem pay_one (he : E ≤ X^2) (hy : 10*E ≤ 21*X*Y) :
    5*(E-Y^2) ≤ 2/3*(2*X+Y)^2 := by
  linarith only [he,hy,sq_nonneg (6*X-13*Y),sq_nonneg Y]

theorem pay_two (he : E ≤ X^2) (hy : 10*E ≤ 30*X*Y) :
    7*(E-Y^2) ≤ 2/3*(3*X+Y)^2 := by
  linarith only [he,hy,sq_nonneg (11*X-15*Y),sq_nonneg Y]

theorem pay_many (hb : 3 ≤ b) (hx : 0 ≤ X) (hy : 0 ≤ Y) (he : E ≤ X^2) :
    (2*(b:ℝ)+3)*(E-Y^2) ≤ 2/3*(((b:ℝ)+1)*X+Y)^2 := by
  have h : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hu : 2*(b:ℝ)+3 ≤ 2/3*((b:ℝ)+1)^2 := by nlinarith [sq_nonneg ((b:ℝ)-3)]
  calc
    _ ≤ (2*(b:ℝ)+3)*X^2 := mul_le_mul_of_nonneg_left
      ((sub_le_self E (sq_nonneg _)).trans he) (by positivity)
    _ ≤ 2/3*((b:ℝ)+1)^2*X^2 := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    _ = 2/3*(((b:ℝ)+1)*X)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right hy) 2) (by norm_num)

theorem pay_loss (hb : 1 ≤ b) (hk : k ≤ 2*b+2) (hz : 1 ≤ z)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (he : E ≤ X^2)
    (h₁ : b=1 → 10*E ≤ 21*X*Y) (h₂ : b=2 → 10*E ≤ 30*X*Y) :
    ((k:ℝ)+1)*(E-z*Y^2) ≤ 2/3*(((b:ℝ)+1)*X+z*Y)^2 := by
  have hu : (2*(b:ℝ)+3)*(E-Y^2) ≤ 2/3*(((b:ℝ)+1)*X+Y)^2 := by
    rcases (show b=1 ∨ b=2 ∨ 3 ≤ b by omega) with rfl|rfl|hl
    · norm_num
      exact pay_one he (h₁ rfl)
    · norm_num
      exact pay_two he (h₂ rfl)
    · exact pay_many hl hx hy he
  have hw : (k:ℝ)+1 ≤ 2*(b:ℝ)+3 := by exact_mod_cast (show k+1 ≤ 2*b+3 by omega)
  have hl : E-z*Y^2 ≤ E-Y^2 := by
    linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg Y)]
  rcases le_or_gt (E-Y^2) 0 with hn|hn
  · exact (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (k:ℝ)+1 by positivity) (hl.trans hn)).trans
      (by positivity)
  have hm : ((b:ℝ)+1)*X+Y ≤ ((b:ℝ)+1)*X+z*Y := by
    linarith only [mul_le_mul_of_nonneg_right hz hy]
  calc
    _ ≤ (2*(b:ℝ)+3)*(E-Y^2) := (mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (k:ℝ)+1 by positivity)).trans (mul_le_mul_of_nonneg_right hw hn.le)
    _ ≤ _ := hu.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hm 2) (by norm_num))

end Patterns.Weighted.AxisFlow
