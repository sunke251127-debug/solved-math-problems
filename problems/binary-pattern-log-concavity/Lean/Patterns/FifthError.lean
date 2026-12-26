import Patterns.FifthSmooth
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The remainder in the length expansion

Extend the difference after subtracting the pole to the endpoint.
The extension has a right derivative. This gives a convergent
normalized error, hence also the linear big-O estimate.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Horner Filter Set Topology Asymptotics

variable {t z : ℝ}

def regular (t z : ℝ) :=
  dslope (mainTerm t) t z +
    rho t z * (sum rest ((z-t)*rho t z) (1/z) / scale t z)

theorem regular_at (t : ℝ) : regular t t = offset t := by
  simp [regular,offset,rho,rest_zero]

theorem regular_eq (ht : 0 < t) (he : septic t = 0) (hz : t < z) :
    regular t z = X z - speed t/(z-t) := by
  have hx := (X_spec ht he hz).1
  have hd := sub_pos.mpr hz
  have hu : (z-t)*rho t z = 1/X z := by
    rw [rho,if_neg hz.ne']
    field_simp
  rw [regular,hu,dslope_of_ne _ hz.ne',slope_def_field,rho,if_neg hz.ne',speed]
  change _ + _ * remainder t z = _
  have h := normalized ht he hz
  field_simp
  field_simp at h
  linarith only [h]

theorem regular_diff (ht : 0 < t) (he : septic t = 0) :
    DifferentiableWithinAt ℝ (regular t) (Ioi t) t := by
  have hr := (rho_diff ht he).differentiableWithinAt
  have hu : DifferentiableWithinAt ℝ (fun z : ℝ => 1/z) (Ioi t) t :=
    (show DifferentiableAt ℝ (fun z : ℝ => 1/z) t by fun_prop (disch := positivity)).differentiableWithinAt
  have hd : DifferentiableWithinAt ℝ (fun z => z-t) (Ioi t) t := by fun_prop
  have hs := sum_diff rest (hd.mul hr) hu
  exact (main_slope ht he).differentiableWithinAt.add
    (hr.mul (hs.div (scale_diff t ht).differentiableWithinAt (scale_pos ht he le_rfl).ne'))

def linear (t : ℝ) := derivWithin (regular t) (Ioi t) t

theorem X_linear (ht : 0 < t) (he : septic t = 0) :
    Tendsto (fun z => (X z - speed t/(z-t) - offset t)/(z-t)) (𝓝[>] t) (𝓝 (linear t)) := by
  have h := (regular_diff ht he).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ioi t \ {t} = Ioi t by
      ext y
      simp only [mem_Ioi]
      exact and_iff_left_of_imp fun hy => hy.ne'] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_field,regular_at,regular_eq ht he hz]

theorem X_error (ht : 0 < t) (he : septic t = 0) :
    (fun z => X z - speed t/(z-t) - offset t) =O[𝓝[>] t] (fun z => z-t) := by
  refine isBigO_of_div_tendsto_nhds ?_ _ (X_linear ht he)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact fun h => ((sub_pos.mpr (show t < z from hz)).ne' h).elim

end Patterns.Weighted.Fifth.Steps
