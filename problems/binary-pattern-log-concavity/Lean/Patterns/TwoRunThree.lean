import Patterns.TwoRun
import Patterns.EvenLimitBound
import Patterns.CutoffOptimal

namespace Patterns.TwoRun

/-- In the three-bit model every supported positive column lies strictly
above the corresponding two-run column constant, for both parities. -/
theorem three_scaledGap_bound (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hi : k ≤ (2*n-2)/3) : column 1 k < Patterns.scaledGap n k := by
  unfold column
  rw [C_one, Nat.cast_one, mul_one]
  by_cases he : k % 2 = 0
  · rw [(Nat.even_iff.mpr he).neg_one_pow, one_mul]
    exact scaledGap_even_fibonacci_bound n k hn hk hi he
  · have ho : k % 2 = 1 := by omega
    rw [(Nat.odd_iff.mpr ho).neg_one_pow, neg_one_mul, neg_div, ← sub_eq_add_neg]
    exact scaledGap_odd_gt n k hn hk hi ho

end Patterns.TwoRun
