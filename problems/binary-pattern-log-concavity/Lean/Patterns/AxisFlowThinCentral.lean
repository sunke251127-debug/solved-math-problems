import Patterns.AxisFlowThinOuter

/-!
# Error of the two central integrals

In the curvature coordinate double the reading
before making the Gaussian comparison. The
second term must be paid just once.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.thin_central (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (d : ArcSide) :
    let y := thinPower (slotsAt c) (Density.share c.p x z)
    let g := Density.profile c.p x z
    |π*(h.full d .count).mid-(∫ u in (0:ℝ)..10, h.track d .mid .count u)| ≤
        2/10^8*(1+0+y) ∧
    |π*(2*(h.full d .count).curv)-(∫ u in (0:ℝ)..10, 2*h.track d .curv .count u)| ≤
        2/10^8*(1+g+4*slotsAt c*y) := by
  obtain ⟨ht,hu⟩ := thin_angle hr.1
  have hv := h.thin_limit hr hk
  have hm (w : WavePart) := h.outer_read hr ht.le hu (h.thin_small hr hk) d .count w
  have hy := thin_pos (slotsAt c) (Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight).1
  have hg : 0 ≤ Density.profile c.p x z := by rw [← h.drift_profile]; positivity
  dsimp only
  constructor
  · apply le_trans (thin_tail_integral hv (g:=0) (M:=(h.full d .count).mid) le_rfl hy.le
      (h.track_continuous (by omega) d .mid .count)
      (fun _ ha hb => (h.thin_track hr ha hb d).1) (hm .mid))
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hh := thin_tail_integral hv hg
    (show 0 ≤ 4*(slotsAt c:ℝ)*thinPower (slotsAt c) (Density.share c.p x z) by positivity)
    (h.track_continuous (by omega) d .curv .count)
    (fun _ ha hb => (h.thin_track hr ha hb d).2) (M:=(h.full d .count).curv) (hm .curv)
  rw [intervalIntegral.integral_const_mul,mul_left_comm π,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Patterns.Weighted.AxisFlow
