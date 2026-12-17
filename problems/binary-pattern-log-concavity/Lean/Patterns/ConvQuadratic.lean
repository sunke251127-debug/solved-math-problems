import Patterns.ConvSum

/-! Two scalar inequalities for adjacent convolution rows.
The formulas also cover the singular corner x=c=1, where the associated
share vanishes. Lean's real division is total. -/

noncomputable section
namespace Patterns.Conv

/-- Reciprocal of the allowed adjacent ratio at coordinate x. -/
def normRatio (c x : ℝ) := x / (x-c)

/-- Parallel sum of nonnegative numbers. In particular 0 ∥ 0 = 0. -/
def parallelSum (u v : ℝ) := u*v/(u+v)

variable {c x y u v : ℝ}

theorem parallelSum_nonneg (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ parallelSum u v :=
  div_nonneg (mul_nonneg hu hv) (add_nonneg hu hv)

theorem parallelSum_sq (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : ℝ) :
    parallelSum u v * (a+b)^2 ≤ u*a^2+v*b^2 := by
  rcases (add_nonneg hu hv).eq_or_lt with he|h
  · rw [show u=0 by linarith, show v=0 by linarith]
    simp [parallelSum]
  rw [parallelSum, div_mul_eq_mul_div, div_le_iff₀ h]
  nlinarith only [sq_nonneg (u*a-v*b)]

theorem parallelSum_max (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ x) (hz : 0 ≤ y)
    (hx : u ≤ x) (hy : v ≤ y) : parallelSum u v ≤ parallelSum x y := by
  rcases (add_nonneg hu hv).eq_or_lt with h|h
  · rw [show u=0 by linarith, show v=0 by linarith]
    simpa [parallelSum] using parallelSum_nonneg hw hz
  rw [parallelSum, parallelSum, div_le_div_iff₀ h (show 0 < x+y by linarith)]
  nlinarith only [mul_nonneg (mul_nonneg hu hw) (sub_nonneg.mpr hy),
    mul_nonneg (mul_nonneg hv hz) (sub_nonneg.mpr hx)]

private theorem tangent (hc : 0 ≤ c) (hx : c ≤ x) {z : ℝ}
    (hz : x = c → z = 0) (r : ℝ) :
    z^2 + 2*c*r*z - c*(x-c)*r^2 ≤ normRatio c x*z^2 := by
  rcases hx.eq_or_lt with e|h
  · rw [hz e.symm, e]
    simp
  rw [normRatio, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr h)]
  nlinarith only [mul_nonneg hc (sq_nonneg (z-(x-c)*r))]

/-- Local inequality at a fixed split of the outermost row. -/
theorem split_quadratic (hc : 0 ≤ c) (hx : c ≤ x) (hy : c ≤ y) (ht : c < x+y)
    (hu : x = c → u = 0) (hv : y = c → v = 0) :
    normRatio c (x+y) ≤ normRatio c x*u^2 + normRatio c y*v^2 + 2*(1-u)*(1-v) := by
  let r := 1/(x+y-c)
  have hr : (x+y-c)*r = 1 := mul_one_div_cancel (sub_pos.mpr ht).ne'
  have he : normRatio c (x+y) = 1+c*r := by
    rw [normRatio, show (x+y)/(x+y-c) = (x+y)*r by dsimp [r]; ring]
    linarith
  rw [he]
  have hr' := congrArg (fun z : ℝ => c*r*z) hr
  dsimp only at hr'
  linarith only [tangent hc hx hu r, tangent hc hy hv r,
    sq_nonneg (1-u-v-c*r), hr']

theorem normRatio_anti (hc : 0 ≤ c) (hx : c < x) (hxy : x ≤ y) :
    normRatio c y ≤ normRatio c x := by
  rw [normRatio, normRatio, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [mul_nonneg hc (sub_nonneg.mpr hxy)]

end Patterns.Conv
