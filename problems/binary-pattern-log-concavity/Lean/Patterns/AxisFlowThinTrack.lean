import Patterns.AxisFlowThinBudget

/-!
# Decay in the original standardized coordinates

The two bounds are obtained from the same
pointwise choice of roots. No ordering is
needed in the statement about the integrands.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.thin_track (h : SaddlePoint c z x) (hr : h.range)
    (hu : 10 ≤ u) (ht : u ≤ waveSD c z x*thinAngle c.p) (d : ArcSide) :
    let y := thinPower (slotsAt c) (Density.share c.p x z)
    |h.track d .mid .count u| ≤ 0+5/10^14*thinBudget 0 y*(10/u)^42 ∧
    |h.track d .curv .count u| ≤
      0+5/10^14*thinBudget (Density.profile c.p x z) (4*slotsAt c*y)*(10/u)^42 := by
  have hd := h.sd_pos
  have hp : 0 < u := by linarith only [hu]
  have hv : (c.p:ℝ)*(u/waveSD c z x) ≤ 1/100 := by
    apply le_trans _ (thin_angle_eq (show 0 < c.p from c.hp)).le
    rw [mul_comm] at ht
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mpr ht) (Nat.cast_nonneg _)
  obtain ⟨A,B,hh⟩ := phase_roots c.p x (Density.share c.p x z) (u/waveSD c z x)
  have b : ThinSector h (u/waveSD c z x) A B := ⟨hr,by positivity,hv,hh⟩
  have ha : 10 ≤ waveSD c z x*(u/waveSD c z x) := by rwa [mul_div_cancel₀ _ hd.ne']
  have hm := (h.root_tail hr.2.1 b.sector (ha.trans (le_abs_self _)) hh).1
  have hc := b.curv_tail ha d
  dsimp only at hc
  rw [mul_div_cancel₀ _ hd.ne'] at hm hc
  have hy := thin_pos (slotsAt c) (Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight).1
  have hA : 0 ≤ ‖A‖^(slotsAt c-1) := by positivity
  dsimp only
  rw [← h.drift_profile]
  constructor
  · apply (Complex.abs_re_le_norm _).trans
    apply thin_tail hu le_rfl hy.le hA hm
    have hh' := mul_le_mul_of_nonneg_left
      (show 1 ≤ (u/10)^4 by exact one_le_pow₀ (by linarith only [hu])) hA
    linarith only [b.mid_tail d,hA,hh']
  apply (Complex.abs_re_le_norm _).trans
  apply thin_tail hu (sq_nonneg _) (by positivity) hA hm
  rw [focusBudget] at hc
  linarith only [hc,show 0 ≤ ‖A‖^(slotsAt c-1)*(4*slotsAt c*
    thinPower (slotsAt c) (Density.share c.p x z)) by positivity]

end Patterns.Weighted.AxisFlow
