import Patterns.BulkBudget

/-!
# The finite-p correction to the radius

Retaining the linear term in 1/p twice improves the lower bound
on y to 11.656 + 26/p. No search over p is needed.
-/

noncomputable section
namespace Patterns.Density.Barrier

variable {y a s : ℝ}

private theorem boost (hb : Budget y a s) (hy : 11.656 < y) (ha : 0 < a) (hs : 0 < s)
    {m : ℝ} (hm : 2*m + m^2*s ≤ y) : 11.656 + (4+4*m)*s < y := by
  have hy' : 0 < y := by linarith
  have hu : 4/y ≤ 0.344 := (div_le_iff₀ hy').mpr (by linarith)
  have h1 : 4 + 4*m*s ≤ 2/a + 2*a + 2*y/a*s := by
    field_simp
    linarith only [sq_nonneg (a - 1 - m*s),mul_le_mul_of_nonneg_right hm hs.le]
  unfold Budget at hb
  linarith only [h1,hu,hb,show 0 ≤ a^2/y + 2*a/y^2 + 2*a/y*s by positivity]

theorem Budget.lower (hb : Budget y a s) (hy : 1 ≤ y) (ha : 0 < a) (hs : 0 < s)
    (hs' : s ≤ 1/14) : 11.656 + 26*s < y := by
  have hc := hb.coarse hy ha hs
  have h1 := boost hb hc ha hs (m := 9/2) (by linarith)
  linarith only [boost hb hc ha hs (m := 11/2) (by linarith)]

theorem scale_lower {p : ℕ} {x z : ℝ} (hp : 0 < p) (hx : 0 < x) (h : x < 1)
    (hz : 0 < z) (hd : profile p x z ≤ 1) : 11.656 + 26*(1/p) < scale p x := by
  have hp' : 14 ≤ p := by
    by_contra! h'
    exact hd.not_gt (short_profile hp (by omega) hx h hz)
  have hy := scale_ge hp hx h
  obtain ⟨he,he'⟩ := share_bounds hp hx h hz
  have ha := (tilt_range (zero_lt_one.trans_le hy) he he').1
  exact (budget hp hx h hz hd).lower hy ha (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp'))

end Patterns.Density.Barrier
