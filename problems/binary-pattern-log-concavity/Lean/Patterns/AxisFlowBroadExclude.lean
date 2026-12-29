import Patterns.AxisFlowBroadLower

/-!
# Excluding the entire compact branch

Above height two use the uniform frequency scale.
Below height two, use the height-dependent scale,
which is small enough even at the minimum certified
density margin.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_margin (hh : 1+3/5000000 < H) (hr : 1000000000000000000 ≤ R)
    (hq : q^2 ≤ 3/1000000) (hs : R*q^2 ≤ 2916*H) :
    H/10^8 ≤ 5/6*(H-(1+1/10^12))-H/10^12-(H+1)*q^2*75000-1/10^12 := by
  by_cases hl : 2 ≤ H
  · linarith only [hl,mul_le_mul_of_nonneg_left hq (by linarith only [hl] : 0 ≤ H+1)]
  have hv : q^2 ≤ 6/10^15 := by
    linarith only [hs,hl,mul_le_mul_of_nonneg_right hr (sq_nonneg q)]
  have hm := mul_le_mul (by linarith only [hl] : H+1 ≤ 3) hv (sq_nonneg _) (by norm_num)
  linarith only [hh,hm,hl]

theorem CompactBand.positive (h : CompactBand c z x m) :
    Density.profile c.p x z/10^8 ≤ ∫ u in (0:ℝ)..10, pulseRead c z x (1+1/10^12) u :=
  (broad_margin h.scan.excess h.scan.data.size h.window.ratio.2
    h.window.ratio_height).trans h.lower_integral

theorem CompactScan.impossible (h : CompactScan c z x) : False := by
  obtain ⟨m,hm⟩ := h.band
  linarith only [hm.positive,h.center_budget,h.height]

end Patterns.Weighted.AxisFlow
