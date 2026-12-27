import Patterns.DimerSignPositiveValue

/-!
# The strict finite rate inequality

Compare the determinant and the square of the middle value
with their highest terms separately. The former comparison
is strict at odd length, even if the latter is an equality.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {p : Frame} {b : ℕ} {z : ℝ}

theorem Frame.rate_coeff (hr : p.r=2*b+1) :
    ((p.k:ℝ)+1) * (-p.coefficient p.r) / (p.mid b)^2 = p.topRate b := by
  rw [Frame.odd_high hr,neg_neg,Frame.rate_eq hr]

theorem principal {k d m : ℝ} (hm : 0 < m) (hz : 0 < z) (b : ℕ) :
    (k * (d * z^(2*b+1)) / (m * z^b)^2) / z = k*d / m^2 := by
  rw [pow_succ,mul_comm 2 b,pow_mul]
  have h : 0 < z^b := pow_pos hz _
  field_simp

theorem Frame.finite_rate (hr : p.r=2*b+1) (hz : 0 < z) :
    -p.normalized z / z < p.topRate b := by
  have hM := Frame.middle_pos hr
  have hB := Frame.value_top hr hz
  have hL := mul_pos hM (pow_pos hz b)
  have hd := neg_pos.mpr (Frame.odd_negative hr)
  have hk : 0 < (p.k:ℝ)+1 := by positivity
  have hv := sq_pos_of_pos (p.all_pos hz)
  rw [Frame.normalized,← neg_div,← mul_neg,← Frame.rate_coeff hr]
  calc
    _ < (((p.k:ℝ)+1) * (-(p.coefficient p.r) * z^(2*b+1)) / (p.value z)^2) / z :=
      div_lt_div_of_pos_right
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Frame.odd_det hr hz) hk) hv) hz
    _ ≤ (((p.k:ℝ)+1) * (-(p.coefficient p.r) * z^(2*b+1)) / (p.mid b * z^b)^2) / z :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hL)
          (pow_le_pow_left₀ hL.le hB 2)) hz.le
    _ = _ := principal hM hz _

theorem Frame.loss_bound (p : Frame) (hz : 0 < z) :
    -p.normalized z / z < 4/((p.k:ℝ)+1)+8/((p.m:ℝ)+4) := by
  by_cases he : p.r%2=0
  · have h := Frame.even_gap (show p.r=2*(p.r/2) by omega) hz
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos h) hz).trans (by positivity)
  have hr : p.r=2*(p.r/2)+1 := by omega
  exact (Frame.finite_rate hr hz).trans_le (Frame.rate_bound hr)

end Patterns.Weighted.DimerSign
