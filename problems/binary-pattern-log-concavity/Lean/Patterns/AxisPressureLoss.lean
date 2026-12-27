import Patterns.AxisPressureInteger

/-!
# The loss at a rational trial weight

The loss is a single power of the root ratio divided by a
factor close to one. An upper bound only needs the power and
a positive lower bound on that factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Switch

variable {j : ℕ} {a b q : ℝ}

theorem trial_loss_eq (ha : 0 < a) (ho : j%2=1) :
    loss j (a*(a+1)) * (1 - ratioRoot a^(j+1))^2 =
      (4+1/(a*(a+1))) * ratioRoot a^(j+1) := by
  have hp := pol_pos (show 0 ≤ a*(a+1) by positivity) j
  have hb := (root_pair ha ho).1
  have hr : 1-ratioRoot a^(j+1) =
      (2*a+1)*pol (a*(a+1)) j / (a+1)^(j+1) := by
    rw [eq_div_iff (by positivity),mul_comm]
    exact hb.symm
  rw [hr,loss,ratioRoot,div_pow a,pow_succ (a+1) j,pow_succ a j,mul_pow a]
  field_simp
  <;> ring

theorem trial_loss_le (ha : 0 < a) (ho : j%2=1)
    (hq : ratioRoot a ^ (j+1) ≤ q) (hq' : q < 1)
    (hb : 4+1/(a*(a+1)) ≤ b * (1-q)^2) :
    loss j (a*(a+1)) ≤ b * ratioRoot a ^ (j+1) := by
  have ht : 0 ≤ loss j (a*(a+1)) := by unfold loss; positivity
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (sub_pos.mpr hq'))
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sub_nonneg.mpr hq'.le) (sub_le_sub_left hq 1) 2) ht
  rw [trial_loss_eq ha ho] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right hb
    (pow_nonneg (ratio_range ha).1.le _)).trans_eq (by ring))

end Patterns.Weighted.AxisPressure
