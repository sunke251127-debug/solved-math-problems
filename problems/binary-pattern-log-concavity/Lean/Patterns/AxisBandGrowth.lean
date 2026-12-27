import Patterns.AxisBandElastic

/-!
# Sharp lower curvature bound for the odd branch

The derivative in log weight of the drop is at least the
loss times μ²−μ+1, where μ is the loss elasticity. This
also controls the derivative in ordinary weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Slope Switch Filter Set Topology

variable {m : ℕ} {t : ℝ}

theorem elastic_change (ht : 0 < t) (m : ℕ) :
    ∃ d, HasDerivAt (elasticity m) d t ∧ 1 - elasticity m t ≤ t*d := by
  have hx := inv_pos.mpr ht
  have hi := hasDerivAt_inv ht.ne'
  have hl := (logSum_smooth hx.le m).hasDerivAt.comp t hi
  refine ⟨_,(((hi.mul hl).const_mul (2:ℝ)).const_add (1:ℝ)),?_⟩
  change 1 - elasticity m t ≤
    t * (2 * (-(t^2)⁻¹ * logSum m t⁻¹ +
      t⁻¹ * (deriv (logSum m) t⁻¹ * (-(t^2)⁻¹))))
  have hn := logSum_slope hx m
  rw [show t * (2 * (-(t^2)⁻¹ * logSum m t⁻¹ +
      t⁻¹ * (deriv (logSum m) t⁻¹ * (-(t^2)⁻¹)))) =
      1 - elasticity m t - 2 * deriv (logSum m) t⁻¹ / t^2 by
    unfold elasticity
    field_simp
    <;> ring]
  have he : 2 * deriv (logSum m) t⁻¹ / t^2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn)
      (sq_nonneg t)
  linarith only [he]

theorem loss_pos (ht : 0 < t) (m : ℕ) : 0 < loss (2*m+1) t := by
  rw [loss_value ht]
  exact div_pos ht (sq_pos_of_pos (odd_pos (by positivity) m))

theorem response_change (ht : 0 < t) (m : ℕ) :
    ∃ d, HasDerivAt (response m) d t ∧
      loss (2*m+1) t * (elasticity m t ^ 2 - elasticity m t + 1) ≤ t*d := by
  obtain ⟨e,he,hb⟩ := elastic_change ht m
  have hd := (loss_deriv ht m).mul he
  refine ⟨_,hd.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [Ioi_mem_nhds ht] with u hu
    exact elasticity_eq hu m
  rw [elasticity_eq ht]
  have hh := mul_le_mul_of_nonneg_left hb (loss_pos ht m).le
  rw [mul_add t,← mul_assoc t _ (elasticity m t),mul_comm t (_ / t),div_mul_cancel₀ _ ht.ne']
  linarith only [hh]

def marginal (m : ℕ) (x : ℝ) := response m x / x

theorem marginal_change (ht : 0 < t) (hm : 1 ≤ m) :
    ∃ d, HasDerivAt (marginal m) d t ∧ 0 < d := by
  obtain ⟨d,hd,h⟩ := response_change ht m
  refine ⟨_,hd.fun_div (hasDerivAt_id' t) ht.ne',div_pos ?_ (sq_pos_of_pos ht)⟩
  have hh := mul_pos (loss_pos ht m) (sq_pos_of_pos (sub_pos.mpr (elasticity_gt ht hm)))
  rw [elasticity_eq ht]
  linarith only [h,hh]

theorem marginal_strict (hm : 1 ≤ m) : StrictMonoOn (marginal m) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro t ht
    obtain ⟨d,hd,_⟩ := marginal_change ht hm
    exact hd.continuousAt.continuousWithinAt
  intro t ht
  obtain ⟨d,hd,hh⟩ := marginal_change (show 0 < t from interior_subset ht) hm
  rwa [hd.deriv]

end Patterns.Weighted.AxisBand
