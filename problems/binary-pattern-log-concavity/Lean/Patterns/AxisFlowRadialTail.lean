import Patterns.AxisFlowRadialCut

/-!
# Three bounds on the tail of the step distribution

The first moment correction controls the third cumulant
correction. Both use the same normalized variance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

theorem SaddlePoint.radial_tail_bound (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    320*Density.geom (x^c.p) ≤ radialFree (width c.p x) (1/(c.p:ℝ)) := by
  obtain ⟨hx,hu⟩ := h.center.1
  have hd := h.radial_data hr hk
  exact radial_tail (pow_pos hx _) (radial_power_cut hr.1 hx hu hd.narrow)
    (hd.free_le.trans (pow_le_one₀ hd.width_pos.le hd.bound))

theorem RadialData.third (h : RadialData a b q d e) (hq : 320*q ≤ radialFree a b) :
    300*(q*(1+q)*(1+2*q)) ≤ radialFree a b := by
  have ha := h.free_le.trans (pow_le_one₀ h.width_pos.le h.bound (n:=2))
  have hh : q ≤ 1/100 := by linarith only [hq,ha]
  have ht := mul_le_mul_of_nonneg_left
    (show 1+q ≤ 101/100 by linarith only [hh]) h.tail
  have hv := mul_le_mul ht (show 1+2*q ≤ 102/100 by linarith only [hh])
    (by linarith only [h.tail]) (by linarith only [h.tail])
  linarith only [hq,hv,h.tail]

theorem RadialData.short_var (h : RadialData a b q d e) (hq : 320*q ≤ radialFree a b) :
    299/300*radialFree a b ≤ radialTile a b q := by
  have hr := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.tail) : 1 ≤ 1+2*q)
    (mul_nonneg h.tail (add_nonneg zero_le_one h.tail))
  unfold radialTile
  linarith only [hr,h.third hq]

theorem RadialData.speed_floor (h : RadialData a b q d e) (hq : 320*q ≤ radialFree a b) :
    1999/1000*a ≤ radialSpeed a d e := by
  have hv : a^2 ≤ 9/100*a := by rw [sq]; exact mul_le_mul_of_nonneg_right h.narrow.le h.width_pos.le
  unfold radialSpeed
  linarith only [h.free_le,hq,hv,h.balance,h.width_pos,mul_le_of_le_one_left h.pos.le h.lt.le]

end Patterns.Weighted.AxisFlow
