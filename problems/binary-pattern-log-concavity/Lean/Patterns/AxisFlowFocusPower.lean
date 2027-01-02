import Patterns.AxisFlowFocusSize

/-!
# Combining the count amplitude with the decaying power

The product estimate applies to either ordering
of the roots. Choose the one with larger physical
modulus only after both power bounds are available.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.focus_power (h : SaddlePoint c z x) (hr : h.range)
    (ht : (c.p:ℝ)*|t| ≤ 2) (he : 1/4 ≤ Density.share c.p x z)
    (hu : 10 ≤ waveSD c z x*t)
    (hh : PhysicalPair c.p x z t (phaseNative c.p x z t A) (phaseNative c.p x z t B))
    (hy : ‖A‖ ≤ 1) (hc : ‖A-1‖*‖B-1‖ ≤ (waveSD c z x*t)^2/(slotsAt c:ℝ))
    (hp : ‖A‖^(slotsAt c-1)*(waveSD c z x*t/10)^46 ≤ 5/10^14)
    (d : ArcSide) (w : WavePart) :
    (‖h.atAngle d w .count t‖-branchCost c)*(waveSD c z x*t/10)^46 ≤
      5/10^14*(focusBudget (focusDrift c z x)*(waveSD c z x*t/10)^4) := by
  obtain ⟨hx,hx'⟩ := h.center.1
  have ha := focus_distance hc (hh.other_cut (show 0 < c.p from c.hp) hx hx' h.weight ht he)
  have hn : 0 ≤ t := nonneg_of_mul_nonneg_right (by linarith only [hu] :
    0 ≤ waveSD c z x*t) h.sd_pos
  have hs := saddle_scale_pos c
  have hm := (h.focus_norm ht hh hy d w).trans (focus_square h.drift_pos.le hu
    (by positivity) (h.focus_displacement hr.2.1 hn ha))
  have hb := h.branch_retain hr ht he hh d w .count
  have hf := (norm_sub_norm_le (h.atAngle d w .count t)
    (frameRead w .count d c z x t A B)).trans hb
  have hv : ‖h.atAngle d w .count t‖-branchCost c ≤ ‖frameRead w .count d c z x t A B‖ :=
    by linarith only [hf]
  rw [frameRead,norm_mul] at hv
  have hw := hv.trans (mul_le_mul (frame_norm hx hx' _ _ _ _) hm
    (norm_nonneg _) (by positivity))
  apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (waveSD c z x*t/10)^46)).trans
  rw [mul_right_comm (‖A‖^(slotsAt c-1))]
  exact mul_le_mul_of_nonneg_right hp (by unfold focusBudget; positivity)

theorem SaddlePoint.focus_tail (h : SaddlePoint c z x) (hr : h.range)
    (ht : (c.p:ℝ)*|t| ≤ 2) (he : 1/4 ≤ Density.share c.p x z)
    (hu : 10 ≤ waveSD c z x*t) (d : ArcSide) (w : WavePart) :
    (‖h.atAngle d w .count t‖-branchCost c)*(waveSD c z x*t/10)^46 ≤
      5/10^14*(focusBudget (focusDrift c z x)*(waveSD c z x*t/10)^4) := by
  obtain ⟨A,B,hh⟩ := phase_roots c.p x (Density.share c.p x z) t
  obtain ⟨hx,hx'⟩ := h.center.1
  have hh' := h.focus_product hh
  obtain ⟨ha,hb⟩ := h.root_tail hr.2.1 ht (hu.trans (le_abs_self _)) hh
  obtain ⟨hy,hg⟩ := hh.cut (show 0 < c.p from c.hp) hx hx' h.weight
  have hw : waveCut x t ≤ 1 := (wave_decay hx' (arc_norm hx.le t)).2
  rcases hh.by_modulus (show 0 < c.p from c.hp) hx hx' h.weight with hs|hs
  · exact h.focus_power hr ht he hu hs (hy.trans hw) hh' ha d w
  rw [mul_comm (‖A-1‖)] at hh'
  exact h.focus_power hr ht he hu hs (hg.trans hw) hh' hb d w

end Patterns.Weighted.AxisFlow
