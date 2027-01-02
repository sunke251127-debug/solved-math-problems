import Patterns.AxisFlowHighAccumulation

/-!
# The two consecutive errors at the last odd index

At the last step only the single-step fraction
of the accumulated error survives. Its product
with the number of slots is at most 100000.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem high_pair_price (hn : 10^18 ≤ X+1) (hq : 0 ≤ q)
    (hr : (X+1)*q ≤ 100000) :
    3*q+1/10000000+q*(6+X/10000000) ≤ 1/50 := by
  linarith only [hr,mul_le_mul_of_nonneg_right hn hq]

theorem high_pair (hw : 0 ≤ W) (ht : 0 ≤ t) (hn : 10^18 ≤ X+1)
    (hq : 0 ≤ q) (hr : (X+1)*q ≤ 100000)
    (ha : |A| ≤ (6+X/10000000)*W*t)
    (hb : |B+(1-q)*A| ≤ (3*q+1/10000000)*W*t) :
    -(1/50*W*t) ≤ A+B := by
  have he := high_pair_price hn hq hr
  linarith only [(abs_le.mp hb).1,mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hq,
    mul_le_mul_of_nonneg_right he (mul_nonneg hw ht)]

theorem HighRow.advance (H : HighRow m p n (i+1) s) :
    baseline m i+baseline m (i+1)-1/50*p*loadFactor p n s ≤
      freeMean (tier m p n i 0) s-freeMean (tier m p n (i+2) 0) s := by
  have hn := H.slots_real
  rw [Nat.cast_succ] at hn
  have hh := high_pair (Nat.cast_nonneg p) H.load.1.le hn
    (H.cond_bounds m le_rfl).1.le H.last_fraction (H.accumulate (Nat.le_succ i))
    (H.error_step le_rfl)
  unfold meanError decline at hh
  linarith only [hh]

end Patterns.Weighted.AxisFlow
