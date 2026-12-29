import Patterns.AxisFlowPreciseDrop

/-!
# A single reference bound for every starting length

On the first side the same trial weight works even
when the starting length parameter is below 55.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Switch Low

variable {P K J j n : ℕ} {c : Center} {x y z w b : ℝ}

theorem precise_weight (hp : 1 ≤ P) (hu : z ≤ 506*((max P 55:ℕ):ℝ)^2) :
    z/(P:ℝ)^2 ≤ 506*55^2 := by
  have hj : max P 55 ≤ 55*P := by omega
  have hn : ((max P 55:ℕ):ℝ) ≤ 55*(P:ℝ) := by exact_mod_cast hj
  rw [div_le_iff₀ (by positivity)]
  linarith only [hu,pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2]

theorem precise_drop (hp : 1 ≤ P) (hk : 90000 ≤ K) (hz : 0 < z)
    (hu : z ≤ 506*((max P 55:ℕ):ℝ)^2) :
    drop P (firstOddAtLeast K) z < 1/10^12 := by
  let j := firstOddAtLeast K
  have hj : 90000 ≤ j := hk.trans (le_firstOddAtLeast K)
  have ho : j%2=1 := firstOddAtLeast_odd K
  have he := precise_loss hj ho (by positivity) (precise_weight hp hu)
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
