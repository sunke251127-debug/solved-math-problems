import Patterns.AxisFlowTailCost

/-!
# Excluding nonpositive short rows in a linear activity range

The test level is zero. This uses only the
actual score, with no hypothesis on a starting
width, cutoff, or first-order coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_activity (hp : 1 ≤ c.p) (hw : c.p ≤ 54)
    (hk : 1000000000000000000 ≤ c.k) (ht : z/(c.p:ℝ)^2 ≤ 20000000*c.k) :
    z ≤ 4*(c.k:ℝ)^2 ∧ z ≤ 60000000000*c.k := by
  have hl : (54:ℝ) ≥ c.p := by exact_mod_cast hw
  have hh : (1000000000000000000:ℝ) ≤ c.k := by exact_mod_cast hk
  have hu : 0 < c.p := by omega
  rw [div_le_iff₀ (by positivity)] at ht
  have he : z ≤ 60000000000*(c.k:ℝ) := by
    linarith only [ht,hh,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg c.p) hl 2) (Nat.cast_nonneg c.k)]
  constructor
  · linarith only [he,hh,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg c.k)]
  exact he

theorem SaddleAt.tail_pulse (h : SaddleAt c z x) (hp : 4 ≤ c.p) (hw : c.p ≤ 54)
    (hk : 1000000000000000000 ≤ c.k) (hz : 1 < z)
    (hr : z ≤ 6000000000000*(slotsAt c:ℝ)) (hs : ¬LongWord c) (hi : 0 < c.row z c.k)
    (hd : spaced c z x 10000000000000 3000000000000)
    (hl : 100000 ≤ (slotsAt c:ℝ)*Density.share c.p x z ∧
      (slotsAt c:ℝ) ≤ 10^15*((slotsAt c:ℝ)*Density.share c.p x z)^2) : 0 < c.gap z := by
  by_contra! hg
  have hu := zero_lt_one.trans hz
  have hv := compact_density (show 0 < c.p from c.hp) hw h.1.1 h.1.2 hu
  have hm : PulseData c z x 0 :=
    ⟨hw,hk,hz,h,le_rfl,zero_le_one,by linarith only [hd.2.2],by linarith only [hv]⟩
  have hn := h.pulse_neg hu (h.test_neg hk hu hi le_rfl zero_le_one hg)
  have hb : FarBand c z x 0 :=
    ⟨hm,hn,hd,by linarith only [hv],tail_small_spread hp hw h.1.1 h.1.2 hu hr hd.2.1,
      fun hh => tail_cost (slots_pos c).le hh hl.2⟩
  exact (hb.sparse hs).not_ge hl.1

theorem tail_positive (hp : 18 ≤ c.p) (hw : c.p ≤ 54) (hk : 1000000000000000000 ≤ c.k)
    (hz : 1 < z) (ht : z/(c.p:ℝ)^2 ≤ 20000000*c.k)
    (hs : ¬LongWord c) (hi : Supported c z) : 0 < c.gap z := by
  by_contra! hg
  have hu := zero_lt_one.trans hz
  obtain ⟨x,hx,_⟩ := full_radius hu hi
  obtain ⟨hq,hr⟩ := tail_activity (by omega) hw hk ht
  have hd := hx.eighteen hp hw hk hu hq (hg.trans zero_le_one)
  have hn : (1000000000000000000:ℝ) ≤ slotsAt c :=
    by exact_mod_cast hk.trans (slot_range c).1
  have ht' : z/(c.p:ℝ)^2 ≤ 20000000*(slotsAt c:ℝ) :=
    ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (slot_range c).1) (by norm_num))
  obtain ⟨he,hf⟩ := tail_load hp hw hx.1.1 hx.1.2 hu hn ht'
  have hr' : z ≤ 60000000000*(slotsAt c:ℝ) :=
    hr.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (slot_range c).1) (by norm_num))
  have hr'' : z ≤ 6000000000000*(slotsAt c:ℝ) := by linarith only [hr',hu]
  exact hg.not_gt (hx.tail_pulse (by omega) hw hk hz hr'' hs hi.2.1 hd
    ⟨he,by linarith only [hf,hn]⟩)

end Patterns.Weighted.AxisFlow
