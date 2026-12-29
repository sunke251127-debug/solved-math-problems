import Patterns.AxisFlowRemoteDrop

/-!
# Eliminating large actual parameters for every starting length

The slope argument uses the actual parameter of
the row. A small minimum can therefore still exclude
a long pattern at a crossing.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint LongPattern LastShift CriticalOrder Filter Set

variable {P K J j n i p : ℕ} {c : Center} {x y z w a b u v d s : ℝ}

theorem SaddlePoint.no_discrepancy (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) : ¬h.discrepancy := by
  intro hd
  obtain ⟨o,hs,he⟩ := h.failed_model hr hk hd
  exact he _ (h.model_estimate hr hk hs)

theorem Tight.impossible (h : Tight P K z c) (hp : 1 ≤ P)
    (hk : 1000000000000000000 ≤ K) (ha : 0 ≤ firstCoeff P (firstOddAtLeast K) z)
    (hf : fall c.gap z < 1/10^12 ∨ 1/4 < fall c.gap z) : False := by
  have hc : c.fits P K := h.2.elim (fun e => e.1.2.2.1.1) (fun e => e.1.2.2.1.1)
  obtain ⟨x,H,hr,hd⟩ := h.precise hp hk ha hf
  exact H.no_discrepancy hr (hk.trans hc.2) hd

theorem remote_scale (hk : 1000000000000000000 ≤ K) :
    1-1/10^12 < scale 1 K := by
  have hh : (1000000000000000000:ℝ) ≤ K := by exact_mod_cast hk
  rw [scale,lt_div_iff₀ (by positivity)]
  linarith only [hh]

theorem remote_high (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K) (hz : 0 < z)
    (ha : z ≤ 506*((max P 55:ℕ):ℝ)^2) :
    1-2/10^12 < reference P K z := by
  have hd := precise_drop hp (by omega : 90000 ≤ K) hz ha
  have hh := (drop_bounds hp hz (firstOddAtLeast_odd K)).1
  apply lt_min
  · linarith only [remote_scale hk]
  change 1-2/10^12 < oddBranch P (firstOddAtLeast K) z
  linarith only [hh,hd,remote_scale (hk.trans (le_firstOddAtLeast K))]

end Patterns.Weighted.AxisFlow
