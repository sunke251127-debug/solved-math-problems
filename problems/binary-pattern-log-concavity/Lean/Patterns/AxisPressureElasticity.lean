import Patterns.AxisPressureVelocity

/-!
# A radical lower bound for the logarithmic slope

At odd score the smaller characteristic root occurs to
an even power. Discarding this nonnegative term gives a
uniform comparison of the drop with the loss in value.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Switch AxisBand Density.Barrier

variable {j : ℕ} {t : ℝ}

theorem velocity_eq (ht : 0 < t) (ho : j%2=1) :
    (1+4*t) * response (j/2) t * pol t j =
      (((j:ℝ)+1) * (2 * pol t (j+1) - pol t j) - pol t j) * loss j t := by
  have hp := pol_pos ht.le j
  have hd := loss_deriv ht (j/2)
  rw [show 2*(j/2)+1 = j by omega] at hd
  have he := hd.unique ((hasDerivAt_pow j t).fun_div
    ((pol_deriv ht j).fun_pow 2) (sq_pos_of_pos hp).ne')
  norm_num at he
  have hr := (div_eq_iff ht.ne').mp he
  rw [hr,loss,show t^j = t^(j-1)*t by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ j)]]
  unfold velocity
  field_simp
  <;> ring

theorem radial_bound (ht : 0 < t) (ho : j%2=1) :
    (((j:ℝ)+1) * disc t - 1) * loss j t ≤ (1+4*t) * response (j/2) t := by
  apply le_of_mul_le_mul_right _ (pol_pos ht.le j)
  rw [velocity_eq ht ho]
  have hl : 0 ≤ loss j t := by unfold loss; positivity
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (disc_bound ht ho) (by positivity : 0 ≤ (j:ℝ)+1)) hl
  linarith only [he]

end Patterns.Weighted.AxisPressure
