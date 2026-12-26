import Patterns.BulkExponential

/-!
# A one-variable inequality for the first 89 score cutoffs

The comparison is made with odd score 89. The lower support for
the exponential is a square at 9.25. Clearing the remaining
denominator gives a polynomial of degree five in d ≥ 0.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Real

def part (d : ℝ) := 1 + 2.945*d + (2.945*d)^2/2

theorem part_pos {d : ℝ} (hd : 0 ≤ d) : 0 < part d := by
  unfold part
  positivity

theorem part_le {d : ℝ} (hd : 0 ≤ d) : part d ≤ exp (2.945*d) :=
  exp_two_terms (by positivity)

theorem at_point : 0.0345 ≤ 360 * exp (-9.25) := by
  have hu : exp 0.925 ≤ 2.522 := by
    apply le_trans (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 9))
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have ht := pow_le_pow_left₀ (exp_pos _).le hu 10
  rw [← exp_nat_mul,show ↑(10:ℕ)*(0.925:ℝ) = 9.25 by norm_num] at ht
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith only [ht]

theorem polynomial {d : ℝ} (hd : 0 ≤ d) :
    4*(part d)^2*(d+0.0002-1/90) < (1+d)*0.0345*(11.25*part d-10.607)^2 := by
  unfold part
  linarith only [hd,sq_nonneg d,pow_nonneg hd 4,pow_nonneg hd 5,
    mul_nonneg hd (sq_nonneg (d-0.045)),sq_nonneg (d-0.047)]

theorem ninety {d r : ℝ} (hd : 0 ≤ d) (hr : r*part d ≤ 10.607) :
    d + 0.0002 - 1/90 < (1+d) * (360 * exp (-r)) := by
  have hw := part_pos hd
  have hz : 1 ≤ part d := by unfold part; linarith [sq_nonneg (2.945*d)]
  have ht : 11.25*part d-10.607 ≤ 2*part d*exp ((9.25-r)/2) := by
    linarith only [hr,mul_le_mul_of_nonneg_left (add_one_le_exp ((9.25-r)/2)) hw.le]
  have hs := pow_le_pow_left₀ (by linarith) ht 2
  rw [mul_pow,← exp_nat_mul,show ↑(2:ℕ)*((9.25-r)/2) = 9.25-r by push_cast; ring] at hs
  have ha := mul_le_mul at_point hs (sq_nonneg _) (by positivity)
  rw [show 360*exp (-9.25)*((2*part d)^2*exp (9.25-r)) =
    360*exp (-r)*(2*part d)^2 by
      rw [show -r = -9.25 + (9.25-r) by ring,exp_add]; ring] at ha
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*(part d)^2 by positivity)
  linarith only [polynomial hd,mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+d by positivity)]

end Patterns.Density.Barrier
