import Patterns.AxisFlowFirstSpeed

/-!
# Explicit lower bracket at widths one and two

Choose the radius so that both the geometric mean
and the square root contribution fit into the
prescribed excess above the limiting speed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem first_start (hp : p=1 ∨ p=2) (hx : 0 < x) (hu : x ≤ 1/2) (hz : 0 < z)
    (hd : 0 < d) (ha : x ≤ d/8) (hb : x ≤ z*d^2) :
    AxisPressure.speed p z x ≤ initialSpeed p+d := by
  have hf : x < 1 := by linarith only [hu]
  have hg : Density.geom x ≤ 2*x := by
    rw [Density.geom,div_le_iff₀ (sub_pos.mpr hf)]
    nlinarith only [hx,hu]
  rcases hp with rfl|rfl
  · have he : Density.share 1 x z ≤ d := by
      apply le_of_sq_le_sq _ hd.le
      apply le_of_mul_le_mul_left _ (show 0 < 4*z by positivity)
      apply (share_one_bound hx hf hz).trans
      linarith only [hb,hx]
    rw [speed_one,initialSpeed,if_pos rfl]
    linarith only [hg,ha,hd,he]
  have he := (Density.share_bounds (by decide : 0 < 2) hx hf hz).2
  have hi := mul_le_of_le_one_left (Density.mean_nonneg (by decide : 0 < 2) hx hf) he.le
  have hm := Density.mean_le_geom (by decide : 0 < 2) hx hf
  have hc : Density.cost 2 = 0 := by norm_num [Density.cost]
  rw [AxisPressure.speed,Density.slope,hc,initialSpeed,if_neg (by decide : 2 ≠ 1)]
  linarith only [hi,hm,hg,ha,hd]

end Patterns.Weighted.AxisFlow
