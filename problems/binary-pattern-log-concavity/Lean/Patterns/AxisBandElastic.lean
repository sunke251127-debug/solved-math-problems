import Patterns.AxisBandResponse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Elasticity of the odd loss without hyperbolic functions

For the reversed polynomial A and its logarithmic derivative
L, the elasticity of the original loss is 1 + 2 L(1/t)/t.
Its possible decrease is controlled by the monotonicity of L.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Slope Switch Filter Set Topology

variable {m : ℕ} {x t : ℝ}

def elasticity (m : ℕ) (t : ℝ) := 1 + 2 * (t⁻¹ * logSum m t⁻¹)

theorem logSum_pos (hx : 0 ≤ x) (hm : 1 ≤ m) : 0 < logSum m x := by
  cases m with
  | zero => omega
  | succ m =>
    exact add_pos_of_nonneg_of_pos (logSum_nonneg hx m)
      (div_pos (speed_pos hx m) (factor_pos hx m))

theorem elasticity_bounds (ht : 0 < t) (m : ℕ) :
    1 ≤ elasticity m t ∧ elasticity m t ≤ 2*(m:ℝ)+1 := by
  have hx := (inv_pos.mpr ht).le
  unfold elasticity
  constructor
  · exact le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (mul_nonneg hx (logSum_nonneg hx m)))
  linarith only [degree_bound hx m]

theorem elasticity_gt (ht : 0 < t) (hm : 1 ≤ m) : 1 < elasticity m t :=
  lt_add_of_pos_right _ (mul_pos (by norm_num)
    (mul_pos (inv_pos.mpr ht) (logSum_pos (inv_pos.mpr ht).le hm)))

theorem elasticity_eq (ht : 0 < t) (m : ℕ) :
    response m t = loss (2*m+1) t * elasticity m t := by
  rw [response,elasticity,loss_value ht,one_div]
  have ho := odd_pos (inv_pos.mpr ht).le m
  field_simp
  <;> ring

theorem speed_smooth (hx : 0 ≤ x) (m : ℕ) : DifferentiableAt ℝ (speed m) x := by
  induction m with
  | zero => exact (hasDerivAt_const x (1:ℝ)).differentiableAt
  | succ m ih =>
    have hd := (factor_deriv hx m).fun_pow 2
    exact ((ih.hasDerivAt.fun_div hd (sq_pos_of_pos (factor_pos hx m)).ne').const_add
      (1:ℝ)).differentiableAt

theorem logSum_smooth (hx : 0 ≤ x) (m : ℕ) : DifferentiableAt ℝ (logSum m) x := by
  induction m with
  | zero => exact (hasDerivAt_const x (0:ℝ)).differentiableAt
  | succ m ih =>
    exact ih.add ((speed_smooth hx m).div (factor_deriv hx m).differentiableAt
      (factor_pos hx m).ne')

theorem logSum_slope (hx : 0 < x) (m : ℕ) : deriv (logSum m) x ≤ 0 := by
  have hd : HasDerivWithinAt (logSum m) (deriv (logSum m) x) (Ioi x) x :=
    (logSum_smooth hx.le m).hasDerivAt.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ioi x \ {x} = Ioi x by
      ext y
      simp only [mem_Ioi]
      exact and_iff_left_of_imp fun hy => hy.ne'] at hd
  apply le_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hh : x < y := hy
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (logSum_anti hx.le hh.le m))
    (sub_nonneg.mpr hh.le)

end Patterns.Weighted.AxisBand
