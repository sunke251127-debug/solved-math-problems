import Ascent.Upper
import Ascent.Lower
import Ascent.Growth

namespace Ascent

open Filter Real
open scoped Topology

theorem pool_bound_at {n m k : Nat} (hk : 0 < k) (hkm : k ≤ m) (hfit : m*(k+4) ≤ n) :
    (m.choose k)^m ≤ A n :=
  (Lower.choose_pow_le_A m k hk hkm).trans (A_mono (by simpa [Nat.mul_comm] using hfit))

/-- Explicit two-sided second-order asymptotics of the actual avoidance count. -/
theorem sharp_log_bounds (n : Nat) (hn : 1 < n) (hlog : 72 ≤ log (n:ℝ)) :
    n*log n - 2*n*log (log n) - 35*n ≤ log (A n:ℝ) ∧
    log (A n:ℝ) ≤ n*log n - 2*n*log (log n) + 33*n := by
  exact Growth.log_asymptotic_of_binomial_bounds n (A n) hn hlog
    (fun _ _ => pool_bound_at) (upper_count n (by omega))

theorem sharp_log_eventually :
    ∀ᶠ n : Nat in atTop,
      n*log n - 2*n*log (log n) - 35*n ≤ log (A n:ℝ) ∧
      log (A n:ℝ) ≤ n*log n - 2*n*log (log n) + 33*n := by
  have hlog : Tendsto (fun n : Nat => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, hlog.eventually_ge_atTop 72] with n hn hl
  exact sharp_log_bounds n hn hl

theorem A_pos (n : Nat) : 0 < A n := by
  have h : A 0 ≤ A n := A_mono (Nat.zero_le n)
  have h₀ : A 0 = 1 := by decide
  omega

end Ascent
