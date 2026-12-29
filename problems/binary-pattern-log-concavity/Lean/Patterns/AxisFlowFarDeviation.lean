import Patterns.AxisFlowFarShare

/-!
# Length of the standardized semicircle

The large lower bound on r x gives two useful
estimates for σ. The bound in terms of r x avoids
a loss when the radius is extremely small.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarCandidate.deviation (h : FarCandidate P K c z x b) (hm : m ≤ 164)
    (hw : BroadWindow c z x b m) :
    waveSD c z x ≤ (slotsAt c:ℝ) ∧ waveSD c z x ≤ 10*((slotsAt c:ℝ)*x) := by
  have hr := slots_pos c
  have hx := h.data.center.1.1
  have ht : (m:ℝ) ≤ 164 := by exact_mod_cast hm
  have hv : Density.spread c.p x (Density.share c.p x z) ≤ 100000 := by
    linarith only [hw.spread,pow_le_pow_left₀ (Nat.cast_nonneg m) ht 2]
  constructor
  · apply le_of_sq_le_sq _ hr.le
    rw [h.data.center.total_spread h.data.weight,sq (slotsAt c:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hv,h.data.size]) hr.le
  have hs := h.space.2.1
  have hg : Density.spread c.p x (Density.share c.p x z) ≤ 100*((slotsAt c:ℝ)*x)*x := by
    rcases le_total x (1/1000000000) with hl|hl
    · linarith only [h.small_spread hl,mul_le_mul_of_nonneg_right hs.le hx.le,hx]
    linarith only [hv,mul_le_mul hs.le hl (by norm_num) (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [h.data.center.total_spread h.data.weight]
  linarith only [mul_le_mul_of_nonneg_left hg hr.le]

theorem FarCandidate.radius (h : FarCandidate P K c z x b)
    (hl : (slotsAt c:ℝ)*Density.share c.p x z ≤ 100000) : 1/10 < x := by
  obtain ⟨hx,hh⟩ := h.data.center.1
  have hp := h.width
  have hz := h.data.weight
  have he := (Density.share_bounds (show 0 < c.p from c.hp) hx hh hz).1
  have hk : (K:ℝ) ≤ slotsAt c := by exact_mod_cast h.fits.2.trans (slot_range c).1
  have hu := h.activity.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg K) hk 2)
    (by norm_num))
  have hf : Density.share c.p x z ≤ 1/2 := by
    linarith only [mul_le_mul_of_nonneg_right h.data.size he.le,hl]
  have hq : z*Density.share c.p x z^2 ≤ 4*100000^2 := by
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (Density.share c.p x z)),
      pow_le_pow_left₀ (by positivity) hl 2]
  by_contra! hm
  have hv := (pow_le_pow_of_le_one hx.le hh.le (show 16 ≤ c.p-2 by omega)).trans
    (pow_le_pow_left₀ hx.le hm 16)
  linarith only [far_share (by omega : 2 ≤ c.p) hx hh hz,pow_le_pow_left₀ he.le hf 2,
    mul_le_mul hq hv (pow_nonneg hx.le _) (by norm_num)]

end Patterns.Weighted.AxisFlow
