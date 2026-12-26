import Patterns.BulkWide
import Patterns.BulkRate
import Patterns.LowRoot

/-! A universal comparison with an odd reference column. -/

noncomputable section
namespace Patterns.Density.Barrier
open Real Weighted.Low

variable {m t d : ℝ}

theorem rate_le (ht : 0 < t) (hd : 0 ≤ d)
    (hm : m^2 * exp (5.89*d) ≤ 112.5*t) : m/√t * part d ≤ 10.607 := by
  have hs := Real.sqrt_pos.mpr ht
  have hq := pow_le_pow_left₀ (part_pos hd).le (part_le hd) 2
  rw [← exp_nat_mul,show ↑(2:ℕ)*(2.945*d) = 5.89*d by push_cast; ring] at hq
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,div_pow,sq_sqrt ht.le]
  field_simp
  linarith only [hm,ht,mul_le_mul_of_nonneg_left hq (sq_nonneg m)]

private lemma compare_odd {v : ℝ} (hm : 90 ≤ m) (hv : d + 0.0002 - 1/m < (1+d)*m*v) :
    (1+d)*(m/(m+1)*(1-m*v)) < 0.9999 := by
  have hp : 0 < m := by linarith
  field_simp at hv ⊢
  linarith only [hv,hm]

theorem price {j : ℕ} (ho : j%2 = 1) (hj : 89 ≤ j) (ht : 0 < t) (hd : 0 ≤ d)
    (hm : ((j:ℝ)+1)^2 * exp (5.89*d) ≤ 112.5*t) :
    (1+d)*oddGap j t < 0.9999 := by
  have hl : 90 ≤ (j:ℝ)+1 := by exact_mod_cast (show 90 ≤ j+1 by omega)
  unfold oddGap Patterns.Weighted.scale
  apply compare_odd hl
  exact (wide hd hl (rate_le ht hd hm)).trans_le
    (mul_le_mul_of_nonneg_left (odd_loss ht ho) (by positivity))

end Patterns.Density.Barrier
