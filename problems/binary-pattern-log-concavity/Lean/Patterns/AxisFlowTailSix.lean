import Patterns.AxisFlowTailSmall

/-!
# All weights from actual width six

The linear range overlaps the discrete high
activity comparison. Each potential competing
row at these widths is therefore ruled out
independently of the word length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem six_positive (hp : 6 ≤ c.p) (hw : c.p ≤ 54) (hk : 10^40 ≤ c.k)
    (hz : 1 < z) (ht : z/(c.p:ℝ)^2 ≤ 20000000*c.k)
    (hs : ¬LongWord c) (hi : Supported c z) : 0 < c.gap z := by
  by_contra! hg
  have hh := le_trans (by norm_num : 1000000000000000000 ≤ (10:ℕ)^40) hk
  have hu := zero_lt_one.trans hz
  obtain ⟨x,hx,_⟩ := full_radius hu hi
  have hr := (tail_activity (by omega) hw hh ht).2
  have hd := hx.six hp hw hk hu hr (hg.trans zero_le_one)
  have hm : (10:ℝ)^40 ≤ slotsAt c := by exact_mod_cast hk.trans (slot_range c).1
  have hr' : z ≤ 60000000000*(slotsAt c:ℝ) :=
    hr.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (slot_range c).1) (by norm_num))
  have hr'' : z ≤ 6000000000000*(slotsAt c:ℝ) := by linarith only [hr',hu]
  have hl := tail_load_small (by omega : 2 ≤ c.p) hx.1.1 hx.1.2 hu hm hr''
  exact hg.not_gt (hx.tail_pulse (by omega) hw hh hz hr'' hs hi.2.1 hd hl)

theorem six_all (hp : 1 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hc : c.fits P K) (hl : 6 ≤ c.p) (hh : 10^40 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference P K z < c.gap z := by
  have hj := le_trans (by norm_num : 1000000000000000000 ≤ (10:ℕ)^40) hh
  rcases le_or_gt 18 c.p with he|he
  · exact middle_all hp hw hk hu hc he hj hz hi
  rcases lt_or_ge z 1187800 with ha|ha
  · exact compact_score hp hk hc (by omega) hj hz ha hi
  by_cases hs : LongWord c
  · have hm : (c.p:ℝ) ≤ 18 := by exact_mod_cast he.le
    exact tail_long hp hk hc (by omega) (by omega) (by omega) hz (by linarith only [ha,hm]) hs
  rcases le_total (z/(c.p:ℝ)^2) (20000000*c.k) with ht|ht
  · by_contra! hg
    have hn := six_positive hl (by omega) hh (by linarith only [ha]) ht hs (supported hz hi hg)
    exact hg.not_gt ((tail_trial hp hw hk hu ha).trans hn)
  exact loose_above hp hk (by omega) hc hl (by omega) hz ht

end Patterns.Weighted.AxisFlow
