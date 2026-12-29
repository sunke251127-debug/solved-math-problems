import Patterns.AxisFlowDeepUnmarked

/-!
# Excluding long rows from width four upwards

The upper bound on the activity is absolute. For
widths above 54 it implies the original bound on
the scaled argument. For smaller widths use the
joint estimate for the two parities.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

theorem deep_compact_long (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hk : 1000000000000000000 ≤ c.k) (hl : DeepWord c)
    (hz : 1 ≤ z) (hu : z ≤ 1530650) : reference P K z < c.gap z := by
  have hp : 1 ≤ c.p := c.hp
  have hn := zero_le_one.trans hz
  by_cases hw : 55 ≤ c.p
  · apply long_strict hP hK hc hw (by omega) hl.long hn
    have ht : (55:ℝ) ≤ c.p := by exact_mod_cast hw
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu,pow_le_pow_left₀ (by norm_num) ht 2]
  obtain ⟨hr,hs,ht⟩ := slot_range c
  have hd : orderAt c ≤ slotsAt c+1 := by omega
  rcases Nat.mod_two_eq_zero_or_one (slotsAt c) with he|ho
  · apply lt_of_le_of_lt (FiniteAxis.le_flat hc.2 P z)
    obtain ⟨hb,hb'⟩ := boundary_range c hn
    rcases hb' with hb'|hb'
    · have hm := deep_even_common (c.atWeight z hn).model hp (by omega)
        (hk.trans hr) he (n:=usable c) hl hd hb hz hu
      have hv := deep_word_diagonal c hn hl hm
      rw [hb'] at hv
      exact (target_boundary c.hk hr).trans_lt hv
    have hm := deep_unmarked (c.atWeight z hn).model hp (c.hk.trans hr) he
      (n:=usable c) hl hd hb'
    exact (target_flat (by omega : orderAt c ≤ c.k+1)).trans_lt
      (deep_word_diagonal c hn hl hm)
  have hm := deep_odd_common (c.atWeight z hn).model hp (hk.trans hr) ho
    (n:=usable c) hl hd hu
  apply lt_of_le_of_lt (FiniteAxis.le_odd hP hK hn hc.1 (hc.2.trans hr) ho)
  exact (target_odd (div_nonneg hn (sq_nonneg _)) hr hs ht).trans_lt
    (deep_word_diagonal c hn hl hm)

theorem compact_long (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 4 ≤ c.p) (hk : 1000000000000000000 ≤ c.k) (hl : LongWord c)
    (hz : 1 ≤ z) (hu : z ≤ 1530650) : reference P K z < c.gap z :=
  deep_compact_long hP hK hc hk (hl.deep hp) hz hu

end Patterns.Weighted.AxisFlow
