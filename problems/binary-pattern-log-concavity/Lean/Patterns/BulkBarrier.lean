import Patterns.BulkEstimate

/-!
# A uniform exclusion region for density dips

This result is about the exact limiting logarithmic derivatives.
It does not estimate any coefficient remainder at finite scores.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Real

/-- A strict lower bound on the weight for a fixed extra pattern. -/
def bound (p : ℝ) := 72*p^2 * exp (correction (1/p))

theorem depth_bound {p : ℕ} {x z d : ℝ} (hp : 0 < p) (hx : 0 < x)
    (h : x < 1) (hz : 0 < z) (hd : 0 ≤ d) (hl : (1+d)*profile p x z ≤ 1) :
    bound p * exp (5.89*d) < z := by
  have hh : profile p x z ≤ 1 := by
    by_contra! hn
    linarith only [hl,hn,mul_nonneg hd (zero_le_one.trans hn.le)]
  have hp' : 14 ≤ p := by
    by_contra! h'
    exact hh.not_gt (short_profile hp (by omega) hx h hz)
  obtain ⟨he,he'⟩ := share_bounds hp hx h hz
  have hy := scale_ge hp hx h
  obtain ⟨ha,hay⟩ := tilt_range (zero_lt_one.trans_le hy) he he'
  have hs : 1/(p:ℝ) ≤ 1/14 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast hp')
  have ht := (reserve hp hx h hz hd hl).estimate hd hy ha hay (by positivity) hs
    (penalty_le hp' hx h hz hh)
  rw [exp_add] at ht
  unfold bound
  linarith only [mul_lt_mul_of_pos_left ht (show 0 < (p:ℝ)^2 by positivity),mass hp hx h hz]

theorem dip_bound {p : ℕ} {x z : ℝ} (hp : 0 < p) (hx : 0 < x)
    (h : x < 1) (hz : 0 < z) (hd : profile p x z ≤ 1) : bound p < z := by
  simpa using depth_bound hp hx h hz (le_refl 0) (by simpa using hd)

/-- A simpler rational version when the exponential is inconvenient. -/
theorem quadratic {p : ℝ} (hp : 0 < p) : 72*(p+35)^2 + 145800 ≤ bound p := by
  have ht : 0 ≤ correction (1/p) := by unfold correction; positivity
  have he : (70*(1/p))^2 ≤ correction (1/p)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    unfold correction
    exact le_add_of_nonneg_right (by positivity)
  unfold bound
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_two_terms ht) (by positivity))
  have hi := mul_le_mul_of_nonneg_left he (sq_nonneg p)
  unfold correction at hi ⊢
  field_simp at hi ⊢
  linarith only [hi]

end Patterns.Density.Barrier
