import Patterns.AxisFlowWaveTail

/-!
# A fifth power against the geometric decay

At score 278 the target is a rational inequality.
One extra score improves it even after paying
for all five powers of the shifted index.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem fifth_cost (hw : 281 ≤ w) : (w+1)^5*(4/5) ≤ w^5 := by
  have ht : w+1 ≤ 26/25*w := by linarith only [hw]
  have hn : 0 ≤ w := by linarith only [hw]
  linarith only [pow_le_pow_left₀ (by positivity) ht 5,pow_nonneg hn 5]

theorem wave_fifth (hk : 278 ≤ k) :
    10^12*76*((k:ℝ)+3)^5*(4/5)^(k-3) ≤ 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show (278:ℕ)-3=55*5 by decide,pow_mul (4/5:ℝ)]
    norm_num
  | succ i hi ih =>
    have hw : 281 ≤ (i:ℝ)+3 := by exact_mod_cast (by omega : 281 ≤ i+3)
    have ht := fifth_cost hw
    rw [Nat.cast_add_one,show (i:ℝ)+1+3=i+3+1 by ring,
      show i+1-3=i-3+1 by omega,pow_succ (4/5:ℝ) (i-3)]
    linarith only [ih,mul_le_mul_of_nonneg_right ht (show 0 ≤ (4/5:ℝ)^(i-3) by positivity)]

end Patterns.Weighted.AxisFlow
