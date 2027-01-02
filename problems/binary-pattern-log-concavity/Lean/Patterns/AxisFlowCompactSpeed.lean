import Patterns.AxisFlowFullRadius
import Patterns.AxisFlowCompactMargin

/-!
# Comparing the speed and the geometric mean

The speed is at most the geometric mean plus 28.5
for widths at most 54. The earlier length bound
then suffices to compare the squared speed with a
linear function of the geometric mean.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem speed_ceiling (hp : 1 ≤ p) (hw : p ≤ 54) (hx : 0 < x)
    (hu : x < 1) (hz : 0 < z) :
    AxisPressure.speed p z x ≤ 57/2+Density.geom x := by
  have hh : (p:ℝ) ≤ 54 := by exact_mod_cast hw
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hu hz
  have hd : -(1:ℝ)/2 ≤ saddleLoss p x := by
    unfold saddleLoss Density.cost
    linarith only [Density.mean_midpoint hp hx hu]
  rw [AxisPressure.speed,saddle_speed]
  linarith only [hh,hf,mul_le_mul_of_nonneg_left hd he.le]

theorem SaddleAt.limit_speed (h : SaddleAt c z x) (hn : c.n < 163*c.k) :
    AxisPressure.speed c.p z x ≤ 163 := by
  apply le_of_mul_le_mul_right _ (slots_pos c)
  rw [h.balance]
  have hh := (slot_range c).1
  have hl : usable c ≤ c.n := Nat.sub_le _ _
  exact_mod_cast (show usable c+1 ≤ 163*slotsAt c by omega)

theorem SaddleAt.geom_le (h : SaddleAt c z x) (hz : 0 < z) (hn : c.n < 163*c.k) :
    Density.geom x ≤ 163 := by
  have hi : 0 ≤ initialSpeed c.p := by unfold initialSpeed; split <;> norm_num
  exact (le_add_of_nonneg_left hi).trans ((speed_lower (show 0 < c.p from c.hp) h.1.1 h.1.2 hz).trans
    (h.limit_speed hn))

theorem SaddleAt.speed_square (h : SaddleAt c z x) (hz : 0 < z)
    (hw : c.p ≤ 54) (hn : c.n < 163*c.k) :
    AxisPressure.speed c.p z x^2 ≤ 813*(1+Density.geom x) := by
  have hg := Density.geom_pos h.1.1 h.1.2
  have he : 0 ≤ AxisPressure.speed c.p z x := by rw [h.2]; positivity
  apply (pow_le_pow_left₀ he (speed_ceiling (show 0 < c.p from c.hp) hw h.1.1 h.1.2 hz) 2).trans
  linarith only [hg,mul_le_mul_of_nonneg_left (h.geom_le hz hn) hg.le]

end Patterns.Weighted.AxisFlow
