import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A pair estimate suited to summation in a common order. Units are normalized
by the component size. The final scalar inequalities include all boundary cases. -/
namespace Screening.Forest

noncomputable def adj (S D w d : ℝ) :=
  w*(1-S)/2+d*D/2-(w^2+d^2)/8

noncomputable def target (D w d : ℝ) :=
  1/4+|D+d/2|/2+(D+d/2)^2/4+w/4

noncomputable def both (S D w d : ℝ) :=
  S-S^2+D^2 + adj S D w d

noncomputable def one (S D w d : ℝ) :=
  (S+D)/2-(S^2-D^2)/4 + adj S D w d

theorem remote {z : ℝ} : z ≤ 1/4+|z|/2+z^2/4 := by
  linarith only [le_abs_self z,sq_nonneg (z-1)]

theorem one_small {S D w d : ℝ} (p : 0 ≤ D) (q : D ≤ 1)
    (dw : |d| ≤ w) (small : w ≤ 1) : one S D w d ≤ target D w d := by
  have a := mul_le_mul_of_nonneg_right (neg_le_abs d) (sub_nonneg.mpr q)
  have b := mul_nonneg (sub_nonneg.mpr dw) (show 0 ≤ 2-w-|d| by linarith only [dw,small])
  have c := mul_nonneg (abs_nonneg d) p
  unfold one adj target
  linarith only [a,b,c,sq_abs d,sq_nonneg d,sq_nonneg (S-1+w),le_abs_self (D+d/2)]

theorem coarse_adjusted (S D w d : ℝ) :
    S-(S^2-D^2)/2+adj S D w d ≤ 1/2+(D+d/2)^2/2-d^2/4 := by
  unfold adj
  linarith only [sq_nonneg (2*S-2+w)]

theorem adjusted_large {D w d : ℝ} (p : 0 ≤ D) (q : D ≤ 1)
    (big : 1 ≤ w) : 1/2+(D+d/2)^2/2-d^2/4 ≤ target D w d := by
  unfold target
  have a : 0 ≤ |D+d/2| := abs_nonneg _
  rcases le_total |D+d/2| 1 with x|x
  · linarith only [big,sq_abs (D+d/2),mul_nonneg a (sub_nonneg.mpr x),a,sq_nonneg d]
  have y : |D+d/2|-1 ≤ |d|/2 := by
    have e := abs_add_le D (d/2)
    rw [abs_of_nonneg p,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at e
    linarith only [e,q]
  linarith only [big,sq_abs (D+d/2),sq_abs d,sq_nonneg d,
    mul_self_le_mul_self (sub_nonneg.mpr x) y]

end Screening.Forest
