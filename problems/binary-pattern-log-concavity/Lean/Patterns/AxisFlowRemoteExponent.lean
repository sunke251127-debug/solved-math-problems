import Patterns.AxisFlowRemoteCoordinate
import Patterns.BulkRate

/-!
# Bounding the exponent by the lower iterate

The exponential lower bound for the odd-column loss
is expressed using the reciprocal square root of the
relative activity. The two iterates replace that
radical in the exponent.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem remote_radical (hy : y ∈ Icc (0:ℝ) 1) (hy' : y ≤ 1/10^12)
    (ht : 0 < t) (he : 1-y=4*t*y) (j : ℕ) :
    1/Real.sqrt t ≤ 20001/10000*upper j y := by
  have hu := upper_pos hy j
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,one_pow,Real.sq_sqrt ht.le,div_le_iff₀ ht]
  have hh : y ≤ upper j y^2 := by
    linarith only [paired hy j,mul_nonneg hu.le (width_nonneg hy j)]
  linarith only [he,hy',mul_le_mul_of_nonneg_left hh ht.le]

theorem remote_exponent (hy : y ∈ Icc (0:ℝ) 1) (hy' : y ≤ 1/10^12)
    (ht : 0 < t) (he : 1-y=4*t*y) (hp : P ≤ 54)
    (hj : 1000000000000000000 ≤ j) (ha : 0 ≤ profile P j y) :
    ((j:ℝ)+1)/Real.sqrt t ≤ 2003/1000*((j:ℝ)*lower j y) := by
  obtain ⟨hu,hh⟩ := remote_upper hy hy' hp hj ha
  have hl := profile_floor hy (by omega : 50 ≤ j) (by omega : 10*(P+2) ≤ j) ha
  rw [← mul_one_div]
  linarith only [mul_le_mul_of_nonneg_left (remote_radical hy hy' ht he j)
    (by positivity : 0 ≤ (j:ℝ)+1),hu,hh,hl]

theorem remote_exponential (ht : 0 < t) (ho : j%2=1)
    (hu : ((j:ℝ)+1)/Real.sqrt t ≤ a) (he : Real.exp a ≤ b) :
    4*(j:ℝ) ≤ j*loss j t*b := by
  have hv := (Real.exp_le_exp.mpr hu).trans he
  have hs := Density.Barrier.odd_loss ht ho
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at hs
  have hh := mul_le_mul_of_nonneg_left hv (by unfold loss; positivity : 0 ≤ loss j t)
  linarith only [mul_le_mul_of_nonneg_left (hs.trans hh) (Nat.cast_nonneg (α:=ℝ) j)]

end Patterns.Weighted.AxisFlow
