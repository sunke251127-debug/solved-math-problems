import Patterns.AxisPressureRadial
import Patterns.AxisWords

/-!
# The reference stays high at small drop

The weight threshold alone forces a large first odd score
if the logarithmic drop is at most one quarter. Both branches
then stay strictly above the trial bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Real Axis AxisBand

variable {P K j : ℕ} {z : ℝ}

theorem scale_cheap (hj : 200 ≤ (j:ℝ)) : 199/200 < scale 1 j := by
  unfold scale
  field_simp
  linarith

theorem large_reference (hp : 1 ≤ P) (hz : 2000 ≤ z/(P:ℝ)^2)
    (hd : drop P (firstOddAtLeast K) z ≤ 1/4) : 23/25 < reference P K z := by
  have ho := firstOddAtLeast_odd K
  have hu := large_score hp hz ho hd
  have hl := small_cost hp hz ho hd
  have ht : 0 < z/(P:ℝ)^2 := by linarith
  have hh : 44 ≤ √(z/(P:ℝ)^2) :=
    (Real.le_sqrt (by norm_num) ht.le).mpr (by linarith)
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr ht)] at hu
  have hK : (firstOddAtLeast K:ℝ) ≤ (K:ℝ)+1 := by exact_mod_cast odd_le_succ K
  change 23/25 < min _ (oddBranch P (firstOddAtLeast K) z)
  apply lt_min
  · exact lt_trans (by norm_num) (scale_cheap (by linarith only [hu,hh,hK]))
  linarith only [hl,scale_cheap (show 200 ≤ (firstOddAtLeast K:ℝ) by linarith only [hu,hh])]

end Patterns.Weighted.AxisPressure
