import Patterns.AxisFlowTinyPower

/-!
# The two central windows in standardized coordinates

Use u = σt throughout. The variance seen by a single
step is u²/r even when the radius is extremely small.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem PulseData.central_scale (h : PulseData c z x b) (hu : 0 ≤ u) (hl : u ≤ 100) :
    0 ≤ u/waveSD c z x ∧ 34*(u/waveSD c z x) ≤ u ∧
      u^2/(slotsAt c:ℝ) ≤ 1/10^14 ∧ (slotsAt c:ℝ)*(u^2/(slotsAt c:ℝ)) = u^2 := by
  have hv := h.center.pulse_sd h.weight
  have hh : 0 ≤ u/waveSD c z x := by positivity
  refine ⟨hh,?_,?_,mul_div_cancel₀ _ (slots_pos c).ne'⟩
  · apply (mul_le_mul_of_nonneg_right h.deviation.le hh).trans_eq
    exact mul_div_cancel₀ _ hv.ne'
  rw [div_le_iff₀ (slots_pos c)]
  linarith only [pow_le_pow_left₀ hu hl 2,h.size]

theorem CompactScan.tiny_approx (h : CompactScan c z x) (hx : x ≤ 1/1000000000)
    (hu : 0 ≤ u) (hl : u ≤ 16)
    (hh : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B) :
    let v := u^2/(slotsAt c:ℝ)
    ‖A-1+↑(v/2:ℝ)‖ ≤ (u/waveSD c z x/2+1/1000000)*v := by
  obtain ⟨ht,hs,hv,_⟩ := h.data.central_scale hu (by linarith only [hl])
  have ha := h.tiny_root hx ht (by linarith only [hs,hl]) (by rw [h.data.standard]; exact hv) hh
  dsimp only at ha
  rwa [h.data.standard] at ha

theorem CompactScan.tiny_window (h : CompactScan c z x) (hx : x ≤ 1/1000000000)
    (hu : 0 ≤ u) (hl : u ≤ 8)
    (hh : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B)
    (ha : ‖A-1‖ ≤ 2*(u^2/(slotsAt c:ℝ))/3) :
    ‖A^(slotsAt c-1)‖ ≤ bellWeight u ∧
      ‖A^(slotsAt c-1)-(bellModel u:ℂ)‖ ≤ (u/68+1/1000)*u^2*bellWeight u := by
  obtain ⟨ht,hs,hv,he⟩ := h.data.central_scale hu (by linarith only [hl])
  have hr := h.large.trans (slot_range c).1
  exact tiny_power (by omega) (by positivity) hv he ht (by linarith only [hs,hl]) hs
    (h.tiny_approx hx hu (by linarith only [hl]) hh) ha

theorem CompactScan.tiny_outer (h : CompactScan c z x) (hx : x ≤ 1/1000000000)
    (hu : 0 ≤ u) (hl : u ≤ 16)
    (hh : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B) :
    ‖A^(slotsAt c-1)‖ ≤ Real.exp (-(u^2/4)) := by
  obtain ⟨_,hs,hv,he⟩ := h.data.central_scale hu (by linarith only [hl])
  have hr := h.large.trans (slot_range c).1
  have ha := (tiny_damping (by positivity) hv (h.tiny_approx hx hu hl hh)).1
  exact tiny_decay (by omega) (by positivity) he ha (by linarith only [hs,hl])

end Patterns.Weighted.AxisFlow
