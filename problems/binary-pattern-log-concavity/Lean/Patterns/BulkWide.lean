import Patterns.BulkNinety

/-!
# Allowing larger odd scores when the reference scale is smaller

Once m ≥ 90 the normalized loss can be compared at m = 90 for
d ≥ 1/45. Near d = 0 we use a uniform quadratic lower bound instead.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Real

variable {d r m : ℝ}

theorem shallow (hd : 0 ≤ d) (hl : d ≤ 1/45) (hr : r*part d ≤ 10.607) :
    22.5*(d+0.0002)^2 < (1+d)*(360*exp (-r)) := by
  have ht : r < 11.25 - 54*(d+0.0002) := by
    apply lt_of_mul_lt_mul_right _ (part_pos hd).le
    apply hr.trans_lt
    unfold part
    have h₂ := mul_le_mul_of_nonneg_left hl hd
    have h₃ := mul_le_mul_of_nonneg_left hl (sq_nonneg d)
    linarith only [hl,h₂,h₃]
  have he : 27*(d+0.0002) < exp ((9.25-r)/2) := by linarith only [ht,add_one_le_exp ((9.25-r)/2)]
  have hi := pow_lt_pow_left₀ he (by positivity) (show 2 ≠ 0 by decide)
  rw [← exp_nat_mul,show ↑(2:ℕ)*((9.25-r)/2) = 9.25-r by push_cast; ring] at hi
  have hu := mul_lt_mul_of_pos_left hi (show (0:ℝ) < 0.0345 by norm_num)
  have hh := hu.trans_le (mul_le_mul_of_nonneg_right at_point (exp_pos _).le)
  rw [mul_assoc 360,← exp_add,show -9.25+(9.25-r) = -r by ring] at hh
  linarith only [hh,sq_nonneg (d+0.0002),mul_nonneg hd (exp_pos (-r)).le]

theorem wide (hd : 0 ≤ d) (hm : 90 ≤ m) (hr : r*part d ≤ 10.607) :
    d + 0.0002 - 1/m < (1+d)*m*(4*exp (-r)) := by
  have hm' : 0 < m := by linarith
  have hn : 90*(d+0.0002-1/m)/m < (1+d)*(360*exp (-r)) := by
    rcases le_total d (1/45) with hl|hl
    · apply lt_of_le_of_lt _ (shallow hd hl hr)
      field_simp
      linarith only [sq_nonneg ((d+0.0002)*m-2)]
    · apply lt_of_le_of_lt _ (ninety hd hr)
      field_simp
      linarith only [mul_nonneg (sub_nonneg.mpr hm)
        (show 0 ≤ 90*m*(d+0.0002)-m-90 by linarith [mul_le_mul_of_nonneg_left hl hm'.le])]
  rw [div_lt_iff₀ hm'] at hn
  linarith only [hn]

end Patterns.Density.Barrier
