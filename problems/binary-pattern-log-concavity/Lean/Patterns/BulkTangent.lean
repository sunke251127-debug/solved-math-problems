import Patterns.BulkScale

/-!
# A supporting inequality for the scaled budget

Complete the square (a + 1/y - 0.064 y)²/y. This retains
the linear effect of a as well as the two finite-p terms.
-/

noncomputable section
namespace Patterns.Density.Barrier

variable {y a s d : ℝ}

private lemma remainder (hy : 11.65 ≤ y) : 4/y - 0.128/y + 1/y^3 ≤ 0.333 := by
  rw [← sub_div]
  have h1 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4-0.128)
    (by norm_num) hy
  have h2 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hy 3)
  linarith only [h1,h2]

private lemma complete (hy : 0 < y) (a : ℝ) :
    0.128*a + 0.128/y - 0.064^2*y ≤ a^2/y + 2*a/y^2 + 1/y^3 := by
  apply sub_nonneg.mp
  convert div_nonneg (sq_nonneg (a + 1/y - 0.064*y)) hy.le using 1
  field_simp
  ring

theorem Reserve.tangent (hb : Reserve y a s d) (hd : 0 ≤ d) (hy : 1 ≤ y) (ha : 0 < a) (hs : 0 < s)
    (hs' : s ≤ 1/14) :
    7.667 + 8*d + 2.128*a + 4*s + (2 + 23.3*s + 52*s^2)/a ≤ (1 + 0.064^2)*y := by
  have hl := (hb.budget hd).lower hy ha hs hs'
  have hy' : 0 < y := by linarith
  have ht : (2 + 23.3*s + 52*s^2)/a ≤ 2/a + 2*y/a*s := by
    field_simp
    linarith only [mul_lt_mul_of_pos_right hl hs,hs]
  unfold Reserve at hb
  linarith only [remainder (by linarith : 11.65 ≤ y),complete hy' a,ht,hb,
    show 0 ≤ 2*a/y*s by positivity]

end Patterns.Density.Barrier
