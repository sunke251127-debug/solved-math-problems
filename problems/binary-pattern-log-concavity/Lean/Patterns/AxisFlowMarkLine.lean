import Patterns.AxisFlowMarkVariance

/-!
# The varying part of the mark on the leading branch

The coefficient of the linear term is exactly
the negative displacement speed. The quadratic
error is controlled by the full variance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem mark_control_cost (ha : 0 ≤ x) (hb : 0 ≤ y) (hc : x ≤ w^2) (hd : y ≤ x)
    (ht : x+y ≤ v) (hu : 0 ≤ u) (hw : 0 ≤ w) (hh : u*w ≤ 5) :
    u*x+2*u*y ≤ 15*w ∧ u*w*x+3*u*w*y ≤ 15*v := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hc hu,mul_le_mul_of_nonneg_left hd hu,
      mul_le_mul_of_nonneg_right hh hw]
  linarith only [mul_le_mul_of_nonneg_right hh ha,mul_le_mul_of_nonneg_right hh hb,ht,ha]

theorem SaddlePoint.line_control (h : SaddlePoint c z x) (hr : h.range)
    (ht : (c.p:ℝ)*|t| ≤ 2) (hh : PhysicalPair c.p x z t U V) :
    MarkControl t (waveLine c.p x (arcPoint x t) (U-V))
      (-slopeMove c.p x (Density.share c.p x z)) (15*c.p)
      (15*Density.spread c.p x (Density.share c.p x z)) := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨hv,hw,hg,hl⟩ := h.mark_variances hr
  have hm := (h.free_control hr t).add (hh.mark (show 0 < c.p from c.hp) hx hu h.weight h.loss ht)
  rw [mark_speed] at hm
  have ha := mark_control_cost (hv.trans hw) hv hg hw hl
    (abs_nonneg _) (Nat.cast_nonneg _) (h.tilt_bound hr)
  exact hm.relax ha.1 ha.2

theorem SaddlePoint.shift_speed (h : SaddlePoint c z x) (hr : h.range) :
    slopeMove c.p x (Density.share c.p x z) ≤
      5*Density.spread c.p x (Density.share c.p x z) := by
  have hs : |saddleTilt c.p x| ≤ 5 := by
    have hp : (1:ℝ) ≤ c.p := by exact_mod_cast c.hp
    linarith only [mul_le_mul_of_nonneg_left hp (abs_nonneg (saddleTilt c.p x)),h.tilt_bound hr]
  obtain ⟨hv,hw,_,hl⟩ := h.mark_variances hr
  have ha := neg_le_abs (saddleTilt c.p x)
  linarith only [mark_speed c.p x z,
    mul_le_mul_of_nonneg_right (ha.trans hs) (add_nonneg (hv.trans hw) hv),hl]

end Patterns.Weighted.AxisFlow
