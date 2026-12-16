import Patterns.WindowRatio

/-! Two exceptional starts for weight monotonicity. A direct factorization
at r=2 isolates the interior maximizer. The r=4 certificate uses the
Bernstein monomials of bidegree (3,3) with integer coefficients. -/

noncomputable section
namespace Patterns.Weighted.Window

private theorem pair (p x y : ℝ) :
    y*(p+1-y)*(p*(p+1)+x)^2 - x*(p+1-x)*(p*(p+1)+y)^2 =
      (y-x)*(p+1)*(p^2*(p+1)*(p+1-x-y)-(2*p+1)*x*y) := by ring

theorem pair_high (p x y : ℝ) (hp : 2 ≤ p) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x*(p+1-x)*(p*(p+1)+y)^2 ≤ y*(p+1-y)*(p*(p+1)+x)^2 := by
  rw [← sub_nonneg,pair]
  have hp0 : 0 ≤ p := by linarith
  have h1 : 1 ≤ p+1-x-y := by linarith
  have h2 : x*y ≤ 1 := mul_le_one₀ (hxy.trans hy) (hx.trans hxy) hy
  have h3 : 2*p+1 ≤ p^2*(p+1) := by
    nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ (p+1)^2 by positivity)]
  have h4 : (2*p+1)*x*y ≤ p^2*(p+1)*(p+1-x-y) := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) h2).trans
      (h3.trans (le_mul_of_one_le_right (by positivity) h1))
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (by positivity)) (sub_nonneg.mpr h4)

/-- Move towards 2/3, from either side. -/
theorem pair_one (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (x ≤ y ∧ y ≤ 2/3) ∨ (2/3 ≤ y ∧ y ≤ x)) :
    x*(1+1-x)*(1*(1+1)+y)^2 ≤ y*(1+1-y)*(1*(1+1)+x)^2 := by
  rw [← sub_nonneg,pair]
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · apply mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (by norm_num))
    nlinarith only [h₁,h₂,mul_le_mul (h₁.trans h₂) h₂ hy (by norm_num)]
  · apply mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h₂) (by norm_num))
    nlinarith only [h₁,h₂,mul_le_mul (h₁.trans h₂) h₁ (by norm_num) hx]

set_option maxHeartbeats 750000 in
theorem four_one (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x^3*(2-x)*(2+5*y+y^2)^2 ≤ y^3*(2-y)*(2+5*x+x^2)^2 := by
  have hx' := sub_nonneg.mpr (hxy.trans hy)
  have hy' := sub_nonneg.mpr hy
  have hy0 := hx.trans hxy
  have hd := sub_nonneg.mpr hxy
  rw [← sub_nonneg]
  have h : 0 ≤ (y-x)*(
      8*(1-x)^3*(1-y)*y^2 +
      4*(1-x)^3*y^3 +
      8*(1-x)^2*x*(1-y)^2*y +
      76*(1-x)^2*x*(1-y)*y^2 +
      36*(1-x)^2*x*y^3 +
      8*(1-x)*x^2*(1-y)^3 +
      76*(1-x)*x^2*(1-y)^2*y +
      262*(1-x)*x^2*(1-y)*y^2 +
      113*(1-x)*x^2*y^3 +
      4*x^3*(1-y)^3 +
      36*x^3*(1-y)^2*y +
      113*x^3*(1-y)*y^2 +
      16*x^3*y^3) := by positivity
  convert h using 1
  ring

end Patterns.Weighted.Window
