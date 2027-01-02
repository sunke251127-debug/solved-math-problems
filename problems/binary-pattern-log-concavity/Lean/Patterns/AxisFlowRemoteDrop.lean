import Patterns.AxisFlowRemotePower

/-!
# Reference slope before the remote tail

The odd branch has logarithmic slope below one
hundredth up to the displayed relative weight.
In particular no late crossing can occur there.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Switch Low

variable {P K J j n : ℕ} {c : Center} {x y z w b : ℝ}

theorem remote_loss (hj : 1000000000000000000 ≤ j) (ho : j%2=1)
    (hx : 0 ≤ x) (ht : x ≤ 10^32) :
    ((j:ℝ)+1)^2*loss j x < 1/100 := by
  have hr : (0:ℝ) < 10^16 := by norm_num
  have hh := remote_power (by omega : 1000000000000000000 ≤ j+1)
  rw [Nat.cast_succ] at hh
  have hu : ratioRoot (10^16)^(j+1) ≤ 1/100 := by
    have hl : (1:ℝ) ≤ ((j:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    exact (le_mul_of_one_le_left (pow_nonneg (ratio_range hr).1.le _) hl).trans
      (hh.trans (by norm_num))
  have hb : x < 10^16*(10^16+1) := by linarith only [ht]
  have he := (loss_strict j (by omega) hx hb).trans_le
    (trial_loss_le hr ho hu (by norm_num)
      (by norm_num : 4+1/((10:ℝ)^16*(10^16+1)) ≤ 5*(1-1/100)^2))
  apply (mul_lt_mul_of_pos_left he (by positivity : 0 < ((j:ℝ)+1)^2)).trans_le
  rw [mul_left_comm _ (5:ℝ)]
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 5)).trans (by norm_num)

theorem remote_drop (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K) (hz : 0 < z)
    (hu : z/(P:ℝ)^2 ≤ 10^32) :
    drop P (firstOddAtLeast K) z < 1/100 := by
  let j := firstOddAtLeast K
  have hj : 1000000000000000000 ≤ j := hk.trans (le_firstOddAtLeast K)
  have ho : j%2=1 := firstOddAtLeast_odd K
  have he := remote_loss hj ho (by positivity) hu
  have hs : scale 1 j ≤ 1 := by
    unfold scale
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hl : 0 ≤ loss j (z/(P:ℝ)^2) := by unfold loss; positivity
  have hq : scale 1 j - oddBranch P j z ≤ ((j:ℝ)+1)*loss j (z/(P:ℝ)^2) := by
    rw [oddBranch,oddGap]
    linarith only [mul_le_mul_of_nonneg_right hs
      (mul_nonneg (by positivity : 0 ≤ (j:ℝ)+1) hl)]
  change drop P j z < _
  linarith only [(drop_bounds hp hz ho).2,he,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg j),
    mul_nonneg (by positivity : 0 ≤ (j:ℝ)+1) hl]

end Patterns.Weighted.AxisFlow
