import Patterns.AxisBandGap

/-!
# The second logarithmic derivative from three variances

The first derivative uses the second difference of three means.
Its derivative uses the same difference of three variances.
Both formulas apply before imposing any comparison with the reference.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis

variable {c : Center} {z : ℝ}

def spreadChange (c : Center) (z : ℝ) :=
  variance c (c.k-1) z + variance c (c.k+1) z - 2 * variance c c.k z

def tilt (c : Center) (z : ℝ) := multiple c z * bend c z

def turn (c : Center) (z : ℝ) :=
  multiple c z * (bend c z ^ 2 + spreadChange c z)

theorem bend_deriv (hz : 0 < z) (h : Supported c z) :
    HasDerivAt (bend c) (spreadChange c z / z) z := by
  have hl := mean_deriv hz h.1
  have hm := mean_deriv hz h.2.1
  have hr := mean_deriv hz h.2.2
  rw [spreadChange,sub_div,add_div,mul_div_assoc]
  exact (hl.add hr).sub (hm.const_mul (2:ℝ))

theorem multiple_deriv (hz : 0 < z) (h : Supported c z) :
    HasDerivAt (multiple c) (tilt c z / z) z := by
  have hd := (gap_deriv hz h).const_sub ((c.k:ℝ)+1)
  rw [neg_div,neg_neg] at hd
  exact hd

theorem tilt_deriv (hz : 0 < z) (h : Supported c z) :
    HasDerivAt (tilt c) (turn c z / z) z := by
  have he : turn c z / z = tilt c z / z * bend c z + multiple c z * (spreadChange c z / z) := by
    unfold turn tilt
    ring
  rw [he]
  exact (multiple_deriv hz h).mul (bend_deriv hz h)

theorem spread_bounds (hz : 0 < z) (h : Supported c z) :
    -(ceiling c c.k : ℝ)^2 / 2 ≤ spreadChange c z ∧
      spreadChange c z ≤ ((ceiling c (c.k-1) : ℝ)^2 + (ceiling c (c.k+1) : ℝ)^2) / 4 := by
  unfold spreadChange
  constructor
  · linarith only [variance_nonneg hz.le h.1,variance_nonneg hz.le h.2.2,
      variance_quarter c c.k hz.le]
  linarith only [variance_quarter c (c.k-1) hz.le,variance_quarter c (c.k+1) hz.le,
    variance_nonneg hz.le h.2.1]

end Patterns.Weighted.AxisBand
