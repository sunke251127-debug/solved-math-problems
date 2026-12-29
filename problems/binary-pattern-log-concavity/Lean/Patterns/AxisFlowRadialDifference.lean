import Patterns.AxisFlowRadialData

/-!
# The squared speed minus the variance

The term involving the mesh is positive. The remaining
difference depends only on the width and the two fractions
d and e.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

def radialDifference (a d e : ℝ) := a+(1/2-e*d)^2+e*((e*d)^2-1/4)

theorem radial_identity (hd : d = 1/2-a+q) (b e : ℝ) :
    radialSpeed a d e^2-radialVar a b q d e =
      radialDifference a d e+(1+e)*a*b := by
  rw [hd]
  unfold radialSpeed radialVar radialFixed radialTile radialFree radialMix radialDifference
  ring

theorem RadialData.width_pos (h : RadialData a b q d e) : 0 < a := h.step.trans h.free

theorem RadialData.free_pos (h : RadialData a b q d e) : 0 < radialFree a b :=
  mul_pos h.width_pos (sub_pos.mpr h.free)

theorem RadialData.free_le (h : RadialData a b q d e) : radialFree a b ≤ a^2 := by
  rw [radialFree,sq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ h.step.le) h.width_pos.le

theorem RadialData.tile_le (h : RadialData a b q d e) :
    radialTile a b q ≤ radialFree a b :=
  sub_le_self _ (mul_nonneg h.tail (add_nonneg zero_le_one h.tail))

theorem RadialData.var_bound (h : RadialData a b q d e) :
    radialVar a b q d e ≤ 2*a^2+1/4 := by
  have hf : radialMix e ≤ 1 := by
    exact (mul_le_of_le_one_right h.share.le (sub_le_self 1 (sq_nonneg e))).trans h.lt.le
  have hg := (mul_le_of_le_one_left h.tile h.lt.le).trans h.tile_le
  unfold radialVar radialFixed
  linarith only [h.free_le,hg,mul_le_of_le_one_left (sq_nonneg d) hf,
    pow_le_pow_left₀ h.pos.le h.half 2]

theorem RadialData.difference (h : RadialData a b q d e) :
    radialDifference a d e < 73/10000*(2*a+1/4) := by
  have ha : a^2 ≤ a := by rw [sq]; exact mul_le_of_le_one_right h.width_pos.le h.bound
  have hh := mul_pos (mul_pos (add_pos zero_lt_one h.share) h.width_pos) h.step
  linarith only [radial_identity h.balance b e,h.test,h.var_bound,ha,hh]

end Patterns.Weighted.AxisFlow
