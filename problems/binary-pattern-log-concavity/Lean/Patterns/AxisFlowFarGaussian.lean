import Patterns.AxisFlowFarPowers

/-!
# Gaussian estimates for the secondary power

In the central interval use a relative error of
one part in a thousand. Outside that interval
the weaker Gaussian envelope is sufficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_gaussian (ha : a ≤ 1/5000+w) :
    Real.exp a ≤ 1001/1000*Real.exp w := by
  apply (Real.exp_le_exp.mpr ha).trans
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (le_trans (far_secant (by norm_num : (0:ℝ) ≤ 1/5000) (by norm_num)) (by norm_num))
    (Real.exp_pos _).le

theorem FarShort.slot_cost (h : FarShort P K c z x b) (u : ℝ) :
    u^2/(slotsAt c:ℝ) ≤ u^2/10^18 :=
  div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    (le_trans (by norm_num) h.data.size)

theorem FarShort.central_scale (h : FarShort P K c z x b) (hu : 0 ≤ u) (hl : u ≤ 10) :
    164*(u/waveSD c z x) ≤ 1/100000 := by
  apply le_of_sq_le_sq _ (by norm_num)
  have hh : 164*(u/waveSD c z x) = broadRatio c z x 164*u := by
    unfold broadRatio
    push_cast
    ring
  rw [hh,mul_pow]
  exact le_trans (mul_le_mul h.ratio_sq (pow_le_pow_left₀ hu hl 2) (sq_nonneg _) (by norm_num))
    (by norm_num)

theorem FarShort.central_power (h : FarShort P K c z x b)
    (hu : 0 ≤ u) (hl : u ≤ 10)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B) :
    ‖B^(slotsAt c-1)‖ ≤ farDamp c z x*(1001/1000*bellModel u) := by
  have hs := h.central_scale hu hl
  have hv := h.data.center.pulse_sd h.data.weight
  apply (h.power hu (hs.trans (by norm_num)) hq (by norm_num : (0:ℝ) ≤ 499999/1000000)
    (by linarith only [pow_le_pow_left₀ (by positivity) hs 2])).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold bellModel
  apply far_gaussian
  linarith only [h.slot_cost u,pow_le_pow_left₀ hu hl 2]

theorem FarShort.inner_power (h : FarShort P K c z x b)
    (hu : 0 ≤ u) (hl : 164*(u/waveSD c z x) ≤ 1/20)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B) :
    ‖B^(slotsAt c-1)‖ ≤ farDamp c z x*(1001/1000*bellWeight u) := by
  have hv := h.data.center.pulse_sd h.data.weight
  apply (h.power hu hl hq (by norm_num : (0:ℝ) ≤ 2/5)
    (by linarith only [pow_le_pow_left₀ (by positivity) hl 2])).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold bellWeight
  apply far_gaussian
  linarith only [h.slot_cost u,sq_nonneg u]

end Patterns.Weighted.AxisFlow
