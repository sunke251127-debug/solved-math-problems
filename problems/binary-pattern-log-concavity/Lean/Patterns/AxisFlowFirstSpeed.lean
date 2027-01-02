import Patterns.AxisFlowThinWeight

/-!
# The left endpoint of the speed interval at every width

Width one has minimal limiting speed 3/2, because
a double tile can then cost just one extra letter.
The discriminant controls the share at the origin
without differentiating a square root there.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

def initialSpeed (p : ℕ) : ℝ := if p=1 then 3/2 else 2

theorem speed_one (x z : ℝ) :
    AxisPressure.speed 1 z x = 3/2+Density.geom x+Density.share 1 x z/2 := by
  simp only [AxisPressure.speed,Density.slope,Density.cost,Density.mean,pow_one,Nat.cast_one]
  ring

theorem speed_lower (hp : 1 ≤ p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    initialSpeed p+Density.geom x ≤ AxisPressure.speed p z x := by
  by_cases h : p=1
  · subst p
    rw [speed_one,initialSpeed,if_pos rfl]
    exact le_add_of_nonneg_right (half_pos (Density.share_bounds hp hx hu hz).1).le
  rw [initialSpeed,if_neg h]
  exact saddle_end (by omega) hx hu hz

theorem share_one_identity (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    (x+4*z)*Density.share 1 x z^2 = x := by
  have hw : Density.words 1 x = x := by
    rw [Density.words,pow_one,mul_div_cancel_right₀ _ (sub_pos.mpr hu).ne']
  have hh := thin_identity 1 hx hz
  rw [hw,pow_one] at hh
  apply mul_right_cancel₀ hx.ne'
  linear_combination hh

theorem share_one_bound (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    4*z*Density.share 1 x z^2 ≤ x := by
  linarith only [share_one_identity hx hu hz,mul_nonneg hx.le (sq_nonneg (Density.share 1 x z))]

end Patterns.Weighted.AxisFlow
