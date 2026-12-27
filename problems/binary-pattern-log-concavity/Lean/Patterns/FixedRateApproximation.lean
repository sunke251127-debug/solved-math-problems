import Patterns.FixedRateScale

/-!
# Realizing every point of the shape curve

Keep p and the ratio parameter r fixed. The first limit in
each term defines normalized. The second limit goes through
actual integer scores and lengths in orientation IV.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Ratio Filter Topology

variable {x r : ℝ} {p : ℕ}

theorem trial_eq (d p t : ℕ) :
    trial p d t =
      4 / ((((d:ℝ)+1+p)/t)*(((d:ℝ)+1+p+1)/t)*spread (Ratio.block ((d:ℝ)+1) t p)) := by
  rw [trial,formula,div_mul_div_comm,div_mul_eq_mul_div,div_div_eq_mul_div]
  ring

theorem trial_scaled (hx : 0 < x) (hp : 1 ≤ p) :
    Tendsto (fun t : ℕ => trial p (slack x t) t) atTop (𝓝 (shape p (1+1/x))) := by
  have hr : 1 < 1+1/x := lt_add_of_pos_right _ (by positivity)
  have hs := spread_pos (pow_gt hr hp)
  have hc := ((rescaled hx (1+p)).mul (rescaled hx (1+p+1))).mul (spread_limit hx p)
  have hd : 0 < x*x*spread ((1+1/x)^p) := by positivity
  rw [shape,add_sub_cancel_left,show 4*(1/x)^2/spread ((1+1/x)^p) =
    4/(x*x*spread ((1+1/x)^p)) by field_simp <;> ring]
  apply (tendsto_const_nhds.div hc hd.ne').congr'
  filter_upwards with t
  rw [trial_eq]
  simp only [Pi.div_apply,Pi.mul_apply,add_assoc]

theorem trial_limit (hr : 1 < r) (hp : 1 ≤ p) :
    Tendsto (fun m : ℕ => trial p (slack (1/(r-1)) (2*m+3)) (2*m+3))
      atTop (𝓝 (shape p r)) := by
  have hm : Tendsto (fun m : ℕ => 2*m+3) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun m : ℕ => m) _ tendsto_id
    intro m
    omega
  have h := trial_scaled (one_div_pos.mpr (sub_pos.mpr hr)) hp
  rw [one_div_one_div,show 1+(r-1)=r by ring] at h
  exact h.comp hm

end Patterns.Weighted.FixedRate
