import Patterns.DensityGeo

/-! A square remainder proves nonnegativity of the second log derivative. -/

noncomputable section
namespace Patterns.Density

private lemma square_sum (n : ℕ) {y : ℝ} (hy : 0 ≤ y) (h : y ≤ 1) :
    (n:ℝ)*y^n*(1-y^2) ≤ y*(1-(y^2)^n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ =>
    have ht := mul_nonneg (mul_nonneg hy (sub_nonneg.mpr (show y^2 ≤ 1 by nlinarith)))
      (sq_nonneg (1-y^(n+1)))
    have hi := mul_le_mul_of_nonneg_left ih (sq_nonneg y)
    rw [pow_succ y n] at ht
    rw [pow_add, pow_add (y^2)]
    rw [← pow_mul, mul_comm 2 n, pow_mul] at hi ⊢
    push_cast
    linarith

private lemma geom_var {x : ℝ} (h : x < 1) :
    geom x * (1 + geom x) = x / (1-x)^2 := by
  have := sub_pos.mpr h
  unfold geom
  field_simp
  ring

theorem variance_nonneg {p : ℕ} {x : ℝ} (hp : 0 < p) (hx : 0 < x) (h : x < 1) :
    0 ≤ variance p x := by
  have hh := pow_lt_one₀ hx.le h hp.ne'
  have hd := sub_pos.mpr h
  have he := sub_pos.mpr hh
  have hy := Real.sqrt_nonneg x
  have hy' : Real.sqrt x ≤ 1 := by nlinarith [Real.sq_sqrt hx.le]
  have h₀ := square_sum p hy hy'
  rw [Real.sq_sqrt hx.le] at h₀
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 2
  simp only [mul_pow, ← pow_mul, mul_comm p 2, pow_mul (Real.sqrt x) 2,
    Real.sq_sqrt hx.le] at h₁
  unfold variance
  rw [mul_assoc ((p:ℝ)^2), geom_var h, geom_var hh, sub_nonneg]
  field_simp
  linarith

end Patterns.Density
