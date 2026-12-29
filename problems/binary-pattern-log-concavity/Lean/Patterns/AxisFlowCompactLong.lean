import Patterns.AxisFlowCompactCommon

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

theorem compact_long (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 4 ≤ c.p) (hk : 1000000000000000000 ≤ c.k) (hl : LongWord c)
    (hz : 1 ≤ z) (hu : z ≤ 1530650) : reference P K z < c.gap z := by
  have hn := zero_le_one.trans hz
  by_cases hw : 55 ≤ c.p
  · apply long_strict hP hK hc hw (by omega) hl hn
    have ht : (55:ℝ) ≤ c.p := by exact_mod_cast hw
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu,pow_le_pow_left₀ (by norm_num) ht 2]
  obtain ⟨hr,hs,ht⟩ := slot_range c
  have hd : orderAt c ≤ slotsAt c+1 := by omega
  rcases Nat.mod_two_eq_zero_or_one (slotsAt c) with he|ho
  · apply lt_of_le_of_lt (FiniteAxis.le_flat hc.2 P z)
    obtain ⟨hb,hb'⟩ := boundary_range c hn
    rcases hb' with hb'|hb'
    · have hm := compact_even_common (c.atWeight z hn).model hp (by omega)
        (hk.trans hr) he (n:=usable c) hl hd hb hz hu
      have hv := word_diagonal c hn hp hl hm
      rw [hb'] at hv
      exact (target_boundary c.hk hr).trans_lt hv
    exact loaded_even hp hl he hn (.inl hb')
  have hm := compact_odd_common (c.atWeight z hn).model hp (hk.trans hr) ho
    (n:=usable c) hl hd hu
  apply lt_of_le_of_lt (FiniteAxis.le_odd hP hK hn hc.1 (hc.2.trans hr) ho)
  exact (target_odd (div_nonneg hn (sq_nonneg _)) hr hs ht).trans_lt
    (word_diagonal c hn hp hl hm)

end Patterns.Weighted.AxisFlow
