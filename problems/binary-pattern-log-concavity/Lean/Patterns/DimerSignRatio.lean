import Patterns.DimerSignTiling

/-!
# The adjacent ratio for the tiling coefficients

Both factors in the ratio decrease on the positive support.
After clearing the two positive denominators this also gives
a comparison in the presence of zeros.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {i j a : ℤ}

def jump (a i : ℤ) : ℝ :=
  ((a:ℝ)-2*i)/(a-i) * (((a:ℝ)-2*i-1)/(i+1))

theorem W_next (ha : i < a) (hi : 0 ≤ i) : W a (i+1) = W a i * jump a i := by
  have hp : 0 < (a:ℝ)-i := sub_pos.mpr (by exact_mod_cast ha)
  have hq : 0 ≤ (i:ℝ) := by exact_mod_cast hi
  rw [jump,div_mul_div_comm,← mul_div_assoc]
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm ((a:ℝ)-i),W_step]

theorem jump_mono (hi : 0 ≤ i) (h : i ≤ j) (hj : 2*(j+1) ≤ a) : jump a j ≤ jump a i := by
  have hx : 0 ≤ (i:ℝ) := by exact_mod_cast hi
  have hy : (i:ℝ) ≤ j := by exact_mod_cast h
  have hz : 2*((j:ℝ)+1) ≤ a := by exact_mod_cast hj
  have hm : 0 ≤ (j:ℝ) := hx.trans hy
  have ha : 0 ≤ (a:ℝ) := by linarith
  have h₁ : 0 < (a:ℝ)-j := by linarith
  have h₂ : 0 < (a:ℝ)-i := by linarith
  apply mul_le_mul
  · rw [div_le_div_iff₀ h₁ h₂]
    linarith only [mul_nonneg ha (sub_nonneg.mpr hy)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (show 0 ≤ (a:ℝ)+1 by positivity) (sub_nonneg.mpr hy)]
  · exact div_nonneg (by linarith) (by positivity)
  exact div_nonneg (by linarith) h₂.le

theorem W_cross (a : ℤ) (h : i ≤ j) :
    W a i * W a (j+1) ≤ W a (i+1) * W a j := by
  rcases (W_nonneg a i).eq_or_lt with hu|hu
  · rw [← hu,zero_mul]
    exact mul_nonneg (W_nonneg _ _) (W_nonneg _ _)
  rcases (W_nonneg a (j+1)).eq_or_lt with hv|hv
  · rw [← hv,mul_zero]
    exact mul_nonneg (W_nonneg _ _) (W_nonneg _ _)
  have hi := (W_bounds hu).1
  have hj := (W_bounds hv).2
  rw [W_next (show j < a by omega) (by omega),
    W_next (show i < a by omega) hi,← mul_assoc,mul_right_comm _ (jump a i)]
  exact mul_le_mul_of_nonneg_left (jump_mono hi h hj) (mul_nonneg hu.le (W_nonneg _ _))

end Patterns.Weighted.DimerSign
