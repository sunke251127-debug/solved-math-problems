import Patterns.ZeroWindow

/-! Two-sided estimates on the approach to the flat cutoff. -/

noncomputable section
namespace Patterns.Weighted.Avoid

theorem Fits.bounds {s e A B C : ℝ} (h : Fits s e A B C)
    (hs : 0 < s) (he : 1 ≤ e) (hb : 0 < B) :
    s/(e+1) ≤ (s+1)*(1-A*C/B^2)-1 ∧
    (s+1)*(1-A*C/B^2)-1 ≤ 6*s/(e+1) := by
  have he' : 0 < e := by linarith
  have h₁ : (e+1)*(s+1)*(A*C) ≤ s*e*B^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < e*(s+e) by positivity)
    have ha := mul_le_mul h.hiL h.hiR (mul_nonneg (by positivity) h.right) (by positivity)
    have hd : (s+e+1)*(e-1) ≤ (s+e)*e := by linarith
    nlinarith only [ha,mul_le_mul_of_nonneg_right hd (show 0 ≤ s*e*B^2 by positivity)]
  have h₂ : s*(e-1)*(e-2)*B^2 ≤ (e+1)*(e+2)*(s+1)*(A*C) := by
    apply le_of_mul_le_mul_left _ (show 0 < s+e by positivity)
    have hh := mul_le_mul_of_nonneg_left h.loR
      (by positivity : 0 ≤ s*(s+e)*B)
    have hm := mul_le_mul_of_nonneg_right h.loL (mul_nonneg (by positivity : 0 ≤ (s+e)*(s+1)) h.right)
    nlinarith only [hh,hm]
  have h₃ : s*(e+1)*B^2 - 6*s*B^2 ≤ (e+1)*(s+1)*(A*C) := by
    apply le_of_mul_le_mul_left _ (show 0 < e+2 by positivity)
    nlinarith only [h₂,show 0 ≤ s*B^2 by positivity]
  constructor <;> field_simp <;> nlinarith only [h₁,h₃]

end Patterns.Weighted.Avoid
