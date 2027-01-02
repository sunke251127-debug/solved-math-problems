import Patterns.AxisFlowBroadSpread

/-!
# A lower bound for the monomer share

Above the excluded radii even width one has enough
monomer weight for the second root to be negligible.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem CompactScan.broad_share (h : CompactScan c z x) :
    1/100000000 ≤ Density.share c.p x z := by
  have hp : 0 < c.p := c.hp
  by_cases hl : 2 ≤ c.p
  · exact le_trans (by norm_num) (h.share hl)
  have he : c.p=1 := by omega
  rw [he]
  obtain ⟨hx,hh⟩ := h.center.1
  have hz := h.data.weight
  have hs := share_one_identity hx hh hz
  have hn := (Density.share_bounds (by decide : 0 < 1) hx hh hz).1
  by_contra! ht
  have hw : x+4*z ≤ 5000000 := by linarith only [hh,h.upper]
  have hm := mul_le_mul hw (pow_le_pow_left₀ hn.le ht.le 2) (sq_nonneg _) (by norm_num)
  linarith only [hm,hs,h.radius_floor]

theorem CompactBand.sd_upper (h : CompactBand c z x m) :
    waveSD c z x ≤ (slotsAt c:ℝ) := by
  have hb : (m:ℝ) ≤ 164 := by exact_mod_cast h.upper
  have hs : Density.spread c.p x (Density.share c.p x z) ≤ (slotsAt c:ℝ) := by
    linarith only [h.window.spread,h.scan.data.size,pow_le_pow_left₀ (Nat.cast_nonneg m) hb 2]
  apply le_of_sq_le_sq _ (slots_pos c).le
  rw [h.scan.center.total_spread h.scan.data.weight,sq (slotsAt c:ℝ)]
  exact mul_le_mul_of_nonneg_left hs (slots_pos c).le

theorem CompactBand.length (h : CompactBand c z x m) :
    pulseEnd c z x ≤ 4*(slotsAt c:ℝ) := by
  rw [pulseEnd]
  have hv := h.scan.center.pulse_sd h.scan.data.weight
  linarith only [h.sd_upper,mul_le_mul_of_nonneg_left Real.pi_lt_four.le hv.le]

end Patterns.Weighted.AxisFlow
