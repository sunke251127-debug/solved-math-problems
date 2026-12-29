import Patterns.AxisPressureOffsetSeparate

/-!
# The reference slope at a high odd index

Use the power bound twice. Each half of the index is at least 45000, and the larger half retains its quadratic factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Switch Low

variable {P K J j n : ℕ} {c : Center} {x y z w b : ℝ}

theorem precise_power (hn : 90000 ≤ n) :
    (n:ℝ)^2*ratioRoot 1513^n < 1/10^14 := by
  let m := n-n/2
  have hm : 45000 ≤ m := by unfold m; omega
  have he : n = n/2+m := by unfold m; omega
  have hh := product_rate (show 45000 ≤ n/2 by omega)
  have ht : (45000:ℝ) ≤ (↑(n/2):ℝ) := by exact_mod_cast (show 45000 ≤ n/2 by omega)
  have hv : (1599/1600:ℝ)^(n/2) < 1/10^12 := by
    linarith only [hh,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht 2)
      (by positivity : 0 ≤ (1599/1600:ℝ)^(n/2))]
  have hs : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (by omega : n ≤ 2*m)
  have hr : ratioRoot 1513 ≤ (1599/1600:ℝ) := by norm_num [ratioRoot]
  have hg := pow_le_pow_left₀ (ratio_range (by norm_num : (0:ℝ) < 1513)).1.le hr n
  have hl := mul_le_mul (pow_le_pow_left₀ (by positivity) hs 2) hg
    (pow_nonneg (ratio_range (by norm_num : (0:ℝ) < 1513)).1.le n) (sq_nonneg _)
  apply lt_of_le_of_lt hl
  rw [show (1599/1600:ℝ)^n = (1599/1600:ℝ)^(n/2)*(1599/1600:ℝ)^m by
    rw [← pow_add,← he]]
  linarith only [mul_le_mul hv.le (product_rate hm).le (by positivity) (by norm_num)]

theorem precise_loss (hj : 90000 ≤ j) (ho : j%2=1)
    (hx : 0 ≤ x) (ht : x ≤ 506*55^2) :
    ((j:ℝ)+1)^2*loss j x < 1/10^12 := by
  have hr : (0:ℝ) < 1513 := by norm_num
  have hh := precise_power (by omega : 90000 ≤ j+1)
  rw [Nat.cast_succ] at hh
  have hu : ratioRoot 1513^(j+1) ≤ 1/100 := by
    have hl : (1:ℝ) ≤ ((j:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    exact (le_mul_of_one_le_left (pow_nonneg (ratio_range hr).1.le _) hl).trans
      (hh.le.trans (by norm_num))
  have hb : x < 1513*(1513+1) := by linarith only [ht]
  have he := (loss_strict j (by omega) hx hb).trans_le
    (trial_loss_le hr ho hu (by norm_num) (by norm_num : 4+1/((1513:ℝ)*(1513+1)) ≤ 5*(1-1/100)^2))
  linarith only [hh,mul_lt_mul_of_pos_left he (by positivity : 0 < ((j:ℝ)+1)^2)]

end Patterns.Weighted.AxisFlow
