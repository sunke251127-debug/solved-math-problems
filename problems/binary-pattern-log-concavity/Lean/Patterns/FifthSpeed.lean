import Patterns.FifthScale
import Patterns.FifthLimits

/-!
# The rate at which the minimizing length escapes

After removing the zero of the top coefficient, the first two
terms of the reversed equation give a positive residue and a finite
constant correction. Both limits are along the full right-hand
neighborhood of the root, not just at the discrete switches.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Horner Set Filter Topology

def mainTerm (t z : ℝ) := eval r21 (1/z) / scale t z

def remainder (t z : ℝ) := sum rest (1/X z) (1/z) / scale t z

def speed (t : ℝ) := mainTerm t t

def offset (t : ℝ) :=
  deriv (mainTerm t) t + (1 / speed t) * (eval r20 (1/t) / scale t t)

variable {t z : ℝ}

theorem speed_pos (ht : 0 < t) (he : septic t = 0) : 0 < speed t :=
  div_pos (next_row ht he) (scale_pos ht he le_rfl)

theorem normalized (ht : 0 < t) (he : septic t = 0) (hz : t < z) :
    X z * (z-t) = mainTerm t z + (1/X z) * remainder t z := by
  obtain ⟨hx,hr⟩ := X_spec ht he hz
  have h := reverse_zero hx hr
  rw [top_row he (ht.trans hz)] at h
  have hd := scale_pos ht he hz.le
  unfold mainTerm remainder
  field_simp
  field_simp at h
  linarith only [h]

theorem main_diff (ht : 0 < t) (he : septic t = 0) : DifferentiableAt ℝ (mainTerm t) t := by
  have hf : Differentiable ℝ (eval r21) := by unfold eval; fun_prop
  have hu : DifferentiableAt ℝ (fun z : ℝ => 1/z) t := by fun_prop (disch := positivity)
  exact ((hf _).comp t hu).div (scale_diff t ht) (scale_pos ht he le_rfl).ne'

theorem remainder_limit (ht : 0 < t) (he : septic t = 0) :
    Tendsto (remainder t) (𝓝[>] t) (𝓝 (eval r20 (1/t) / scale t t)) := by
  have hv : Tendsto (fun z => 1/X z) (𝓝[>] t) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (X_diverges ht he)
  have hu : Tendsto (fun z : ℝ => 1/z) (𝓝[>] t) (𝓝 (1/t)) :=
    (tendsto_const_nhds.div tendsto_id ht.ne').mono_left nhdsWithin_le_nhds
  rw [← rest_zero]
  exact (joint rest hv hu).div
    (scale_diff t ht).continuousAt.continuousWithinAt (scale_pos ht he le_rfl).ne'

theorem X_speed (ht : 0 < t) (he : septic t = 0) :
    Tendsto (fun z => X z * (z-t)) (𝓝[>] t) (𝓝 (speed t)) := by
  have hv : Tendsto (fun z => 1/X z) (𝓝[>] t) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (X_diverges ht he)
  have hm : Tendsto (mainTerm t) (𝓝[>] t) (𝓝 (mainTerm t t)) :=
    (main_diff ht he).continuousAt.continuousWithinAt
  have h := hm.add (hv.mul (remainder_limit ht he))
  rw [zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (normalized ht he hz).symm

theorem X_offset (ht : 0 < t) (he : septic t = 0) :
    Tendsto (fun z => X z - speed t / (z-t)) (𝓝[>] t) (𝓝 (offset t)) := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp (main_diff ht he).hasDerivAt).2
  have hv : Tendsto (fun z => 1/(X z*(z-t))) (𝓝[>] t) (𝓝 (1/speed t)) :=
    tendsto_const_nhds.div (X_speed ht he) (speed_pos ht he).ne'
  apply (hs.add (hv.mul (remainder_limit ht he))).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hx := (X_spec ht he hz).1
  have hd : 0 < z-t := sub_pos.mpr hz
  rw [slope_def_field,speed]
  have h := normalized ht he hz
  field_simp
  field_simp at h
  linarith only [h]

theorem switch_right (ht : 0 < t) (he : septic t = 0) :
    Tendsto switch atTop (𝓝[>] t) :=
  tendsto_nhdsWithin_iff.mpr ⟨switch_limit ht he,Eventually.of_forall (switch_gt ht he)⟩

theorem switch_speed (ht : 0 < t) (he : septic t = 0) :
    Tendsto (fun i : ℕ => ((i:ℝ)+12)*(switch i-t)) atTop (𝓝 (speed t)) := by
  apply ((X_speed ht he).comp (switch_right ht he)).congr'
  filter_upwards with i
  simp only [Function.comp_apply,X_at_switch ht he,Nat.cast_add,Nat.cast_ofNat]

theorem switch_offset (ht : 0 < t) (he : septic t = 0) :
    Tendsto (fun i : ℕ => (i:ℝ)+12 - speed t/(switch i-t)) atTop (𝓝 (offset t)) := by
  apply ((X_offset ht he).comp (switch_right ht he)).congr'
  filter_upwards with i
  simp only [Function.comp_apply,X_at_switch ht he,Nat.cast_add,Nat.cast_ofNat]

end Patterns.Weighted.Fifth.Steps
