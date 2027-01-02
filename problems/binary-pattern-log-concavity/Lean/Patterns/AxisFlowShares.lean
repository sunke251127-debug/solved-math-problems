import Patterns.AxisFlowSum
import Patterns.AxisBandGap

/-!
# Contributions from shorter words to the slope

For each residue-class length we divide its weight by
the full count at the raised score. Summing recovers the
conditional number of extra hits. Taking the second score
difference gives the logarithmic change of the gap.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand Finset

variable {c : Center} {z : ℝ}

def share (c : Center) (l i : ℕ) (z : ℝ) :=
  z * atLength singles c (lengthAt c l) i z / c.row z (i+1)

def increment (c : Center) (l : ℕ) (z : ℝ) :=
  share c l (c.k-2) z + share c l c.k z - 2*share c l (c.k-1) z

theorem share_nn (c : Center) (l i : ℕ) (hz : 0 ≤ z) : 0 ≤ share c l i z :=
  div_nonneg (mul_nonneg hz (nonneg _ _ _ hz)) (c.row_nonneg _ hz)

theorem mean_sum (c : Center) (i : ℕ) (hz : 0 < z) :
    ∑ l ∈ range (steps c), share c l i z = mean c (i+1) z := by
  unfold share
  rw [← sum_div,← mul_sum,← total,total_eq c _ hz,mul_div_cancel₀ _ hz.ne',mean]

theorem bend_sum (hk : 2 ≤ c.k) (hz : 0 < z) :
    ∑ l ∈ range (steps c), increment c l z = bend c z := by
  unfold increment
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,mean_sum c _ hz,mean_sum c _ hz,
    mean_sum c _ hz,show c.k-2+1=c.k-1 by omega,show c.k-1+1=c.k by omega]
  rfl

theorem gap_derivative (hk : 2 ≤ c.k) (hz : 0 < z) (h : Supported c z) :
    HasDerivAt c.gap
      (-(multiple c z * ∑ l ∈ range (steps c), increment c l z) / z) z := by
  rw [bend_sum hk hz]
  exact gap_deriv hz h

end Patterns.Weighted.AxisFlow
