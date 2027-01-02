import Patterns.AxisFlowFirstStart

/-!
# Completing the inverse speed map

A single intermediate value argument treats both small
widths. The speed derivative is positive on the open
interval, so the chosen radius is unique.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem first_radius (hp : p=1 ∨ p=2) (hz : 0 < z) (hy : initialSpeed p < y) :
    ∃! x : ℝ, x ∈ Ioo (0:ℝ) 1 ∧ AxisPressure.speed p z x = y := by
  have hn : 0 < p := by omega
  let d := y-initialSpeed p
  have hd : 0 < d := sub_pos.mpr hy
  let b := d/(1+d)
  have hb : 0 < b := by unfold b; positivity
  have hu : b < 1 := (div_lt_one (by positivity : 0 < 1+d)).mpr (by linarith)
  have hg : Density.geom b = d := by
    rw [Density.geom,div_eq_iff (sub_pos.mpr hu).ne']
    have hh : b*(1+d) = d := div_mul_cancel₀ _ (by positivity : 1+d ≠ 0)
    linarith only [hh]
  have he : initialSpeed p + d = y := by unfold d; ring
  let a := min b (min (1/2) (min (d/8) (z*d^2)))
  have ha : 0 < a := by
    unfold a
    exact lt_min hb (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hab : a ≤ b := min_le_left _ _
  have hl : a ≤ min (1/2) (min (d/8) (z*d^2)) := min_le_right _ _
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hl
  have hs := first_start hp ha h₁ hz hd (le_min_iff.mp h₂).1 (le_min_iff.mp h₂).2
  have ht := speed_lower hn hb hu hz
  rw [hg,he] at ht
  have hc : ContinuousOn (AxisPressure.speed p z) (Icc a b) :=
    fun v hv =>
      (Density.slope_deriv hn (ha.trans_le hv.1) (hv.2.trans_lt hu) hz).continuousAt.continuousWithinAt
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hab hc (show y ∈ Icc _ _ from ⟨hs.trans_eq he,ht⟩)
  have hm : x ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_le hx.1,hx.2.trans_lt hu⟩
  exact ⟨x,⟨hm,h⟩,fun _ hv => (saddle_increasing hn hz).injOn hv.1 hm (hv.2.trans h.symm)⟩

end Patterns.Weighted.AxisFlow
