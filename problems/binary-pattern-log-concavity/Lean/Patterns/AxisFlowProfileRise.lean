import Patterns.AxisFlowProfileContract

/-!
# Propagation of the first correction to larger scores

At sufficiently high scores the nonnegative correction
at one index forces every later correction to be at
least as large. The coordinate can include either endpoint.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Set

variable {P K p r s j n i : ℕ} {u v x y a b z : ℝ}

theorem profile_next (hy : y ∈ Icc (0:ℝ) 1) (hj : 50 ≤ j) (hw : 10*(p+2) ≤ j)
    (hp : 0 ≤ profile p j y) : profile p j y ≤ profile p (j+1) y := by
  have hx : (50:ℝ) ≤ j := by exact_mod_cast hj
  have hh := profile_floor hy hj hw hp
  have hj' : 1 ≤ j := by omega
  have hl := below_next hy (j-1)
  rw [Nat.sub_add_cancel hj'] at hl
  have hu := contract_square hx (lower_mem hy j).1 hh (sub_nonneg.mpr hl)
    (show (1+lower j y)*(upper (j+1) y-lower j y) ≤
        (1-lower j y)*(upper j y-lower (j-1) y) by
      rw [← former_step hy hj']
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (sub_nonneg.mp (width_nonneg hy j)))
        (sub_nonneg.mpr (below_next hy j)))
  have hh' : 11/10 ≤ ((j:ℝ)+2)*lower (j+1) y :=
    hh.trans (mul_le_mul (by linarith) (lower_rises hy j) (lower_mem hy j).1 (by positivity))
  have hv := contract_square (by linarith : 50 ≤ (j:ℝ)+2) (lower_mem hy (j+1)).1 hh'
    (sub_nonneg.mpr (above_next hy j))
    (show (1+lower (j+1) y)*(upper (j+1) y-lower (j+2) y) ≤
        (1-lower (j+1) y)*(upper j y-lower (j+1) y) by
      rw [latter_step hy]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left
        (sub_nonneg.mp (width_nonneg hy (j+1))) 1) (sub_nonneg.mpr (above_next hy j)))
  rw [profile,profile,Nat.add_sub_cancel,Nat.cast_succ]
  linarith only [hu,hv,falls_by hy j,above_next hy (j+1)]

theorem profile_rise (hy : y ∈ Icc (0:ℝ) 1) (hj : 50 ≤ j) (hw : 10*(p+2) ≤ j)
    (hp : 0 ≤ profile p j y) (hr : j ≤ r) : profile p j y ≤ profile p r y := by
  induction r,hr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    exact ih.trans (profile_next hy (by omega) (by omega) (hp.trans ih))

theorem coeff_rise (hp : 1 ≤ p) (hz : 0 ≤ z) (hj : 50 ≤ j) (hw : 10*(p+2) ≤ j)
    (hc : 0 ≤ firstCoeff p j z) (hr : j ≤ r) :
    firstCoeff p j z ≤ firstCoeff p r z :=
  profile_rise (coord_mem hp hz) hj hw hc hr

end Patterns.Weighted.AxisFlow
