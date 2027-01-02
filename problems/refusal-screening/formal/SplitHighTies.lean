import SplitHighEstimates

/-! Dual edges with both endpoint degrees at least four pay for every
missing incidence separately. The two remaining degrees use shorter intervals. -/
namespace Screening.Split.High
variable {A h B η d D a k L U r R X Y Z t c w : ℚ}


theorem tie_test (g : Scale A h B 1) (dd : 0 ≤ d) (kk : 0 ≤ k)
    (ll : 0 ≤ R) (ru : R ≤ U) (cost : k*(d+1) ≤ 2)
    (p : k < fund A h * rateAt h d U) : k < fund A h * tie h d R := by
  have z := g.from_low dd kk (by linarith only [cost])
  rw [tie,mul_min_of_nonneg _ _ g.fpos.le]
  exact lt_min z (g.interpolate dd le_rfl ll ru z p)

theorem high_four (g : Scale A h B 1) (bb : 16 ≤ B)
    (dd : 4 ≤ d) (lo : 0 ≤ R) (hi : R ≤ B-4) :
    1/d < fund A h * tie h d R := by
  have p : 0 < d := by linarith
  have b := g.Bpos
  apply tie_test g p.le (by positivity) lo hi
  · rw [div_mul_eq_mul_div,div_le_iff₀ p]
    linarith
  apply g.estimate p.le (by linarith) (by linarith)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ p]
  have z : (B+(B-4))^3 ≤ 8*(B-4)*B^2 := by
    nlinarith only [bb,mul_nonneg (sub_nonneg.mpr bb) b.le]
  have r : 8*(d+B-3)*(B-4) ≤ 2*d*(B-3)*B := by
    have t : 0 ≤ B^2-7*B+16 := by nlinarith
    linarith only [mul_nonneg (sub_nonneg.mpr dd) t]
  have x := mul_le_mul_of_nonneg_left z (show 0 ≤ d+B-3 by linarith)
  linarith only [x,mul_le_mul_of_nonneg_right r (sq_nonneg B)]

theorem high_eight (g : Scale A h B 1) (bb : 16 ≤ B)
    (dd : 8 ≤ d) (lo : 0 ≤ R) (hi : R ≤ B) :
    1/d < fund A h * tie h d R := by
  have p : 0 < d := by linarith
  have b := g.Bpos
  apply tie_test g p.le (by positivity) lo hi
  · rw [div_mul_eq_mul_div,div_le_iff₀ p]
    linarith
  apply g.simple p.le b.le (r:=1) (by simp) le_rfl (by positivity)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ p]
  linarith only [dd,bb,mul_nonneg (sub_nonneg.mpr dd) (sub_nonneg.mpr bb)]

theorem high_three (g : Scale A h B 1) (bb : 16 ≤ B)
    (lo : 0 ≤ R) (hi : R ≤ B/2) : 1/3 < fund A h * tie h 3 R := by
  apply tie_test g (by norm_num) (by norm_num) lo hi (by norm_num)
  apply g.endpoint (r:=1/2) (L:=8) (by norm_num) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num)

theorem high_two (g : Scale A h B 1) (bb : 16 ≤ B)
    (lo : 0 ≤ R) (hi : R ≤ 3*B/8) : 23/40 < fund A h * tie h 2 R := by
  apply tie_test g (by norm_num) (by norm_num) lo hi (by norm_num)
  apply g.endpoint (r:=3/8) (L:=6) (by norm_num) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num)

end Screening.Split.High
