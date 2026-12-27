import Patterns.AxisFlowDilationMean

/-!
# An adjacent length divided by the current count

No positivity is needed for the shifted numerator.
The response is the logarithmic weight derivative
of the ratio, with the denominator held at its own length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

def lengthRatio (c : Center) (n i : ℕ) (z : ℝ) :=
  counts c z n i / c.row z i

def rateChange (c : Center) (n i : ℕ) (z : ℝ) :=
  z*atLength marked c n i z/c.row z i - lengthRatio c n i z*mean c i z

theorem lengthRatio_nn (c : Center) (hn : 1 ≤ n) (i : ℕ) (hz : 0 ≤ z) :
    0 ≤ lengthRatio c n i z :=
  div_nonneg ((resize c n hn).row_nonneg i hz) (c.row_nonneg _ hz)

theorem lengthRatio_deriv (hn : 1 ≤ n) (hz : 0 < z) (hi : 0 < c.row z i) :
    HasDerivAt (lengthRatio c n i) (rateChange c n i z/z) z := by
  have ht : HasDerivAt (fun x => counts c x n i) (atLength marked c n i z) z := by
    rw [show atLength marked c n i z = raw (resize c n hn) i 1 z / z from
      derivative_eq (resize c n hn) i hz]
    exact row_deriv (resize c n hn) i hz
  have he : rateChange c n i z/z =
      (atLength marked c n i z*c.row z i - counts c z n i*(raw c i 1 z/z)) / c.row z i^2 := by
    unfold rateChange lengthRatio mean
    field_simp
  rw [he]
  exact ht.fun_div (row_deriv c i hz) hi.ne'

theorem rateChange_mul (c : Center) (n : ℕ) (hi : 0 < c.row z i) :
    rateChange c n i z*c.row z i =
      z*atLength marked c n i z-counts c z n i*mean c i z := by
  rw [rateChange,lengthRatio,sub_mul,div_mul_cancel₀ _ hi.ne',mul_right_comm
    (_ / c.row z i) _ (c.row z i),div_mul_cancel₀ _ hi.ne']

end Patterns.Weighted.AxisFlow
