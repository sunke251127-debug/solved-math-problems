import Patterns.AxisFlowTailFourEdge

/-!
# Positive gaps in the linear activity range from width four

The saddle analysis away from the shortest lengths
uses one common variance estimate. The two lower
widths need separate tests only at the boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem SaddleAt.tail_four (h : SaddleAt c z x) (hp : 4 ≤ c.p)
    (hu : c.p ≤ 54) (hk : 10^160 ≤ c.k) (hz : 0 < z) (ht : z ≤ 6000000000000*c.k)
    (hg : c.gap z ≤ 1) : spaced c z x 10000000000000 3000000000000 := by
  have hn : 2*c.k+10000000000000 < c.n := by
    by_contra! hh
    rcases eq_or_lt_of_le hp with hw|hw
    · exact hg.not_gt (edge_four_all hw.symm hk hz.le
        (hh.trans (Nat.add_le_add le_rfl (by norm_num))))
    exact hg.not_gt (tail_five hw hk hz.le ht hh)
  have hr : 3000000000000 < (slotsAt c:ℝ)*x := by
    by_contra! hh
    rcases eq_or_lt_of_le hp with hw|hw
    · exact hg.not_gt (edge_four_all hw.symm hk hz.le (h.quad_length hw.symm hk hz ht hh))
    exact hn.not_ge (h.five_edge_length hw hu hk hz ht hh)
  exact ⟨hn,hr,hr.trans_le (h.radius_spread hz)⟩

theorem four_positive (hp : 4 ≤ c.p) (hw : c.p ≤ 54) (hk : 10^160 ≤ c.k)
    (hz : 1 < z) (ht : z ≤ 6000000000000*c.k)
    (hs : ¬LongWord c) (hi : Supported c z) : 0 < c.gap z := by
  by_contra! hg
  have hh := le_trans (by norm_num : 1000000000000000000 ≤ (10:ℕ)^160) hk
  have hu := zero_lt_one.trans hz
  obtain ⟨x,hx,_⟩ := full_radius hu hi
  have hd := hx.tail_four hp hw hk hu ht (hg.trans zero_le_one)
  have hm : (10:ℝ)^40 ≤ slotsAt c := by
    exact_mod_cast (le_trans (by norm_num : 10^40 ≤ (10:ℕ)^160) (hk.trans (slot_range c).1))
  have hr : z ≤ 6000000000000*(slotsAt c:ℝ) :=
    ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (slot_range c).1) (by norm_num))
  have hl := tail_load_small (by omega : 2 ≤ c.p) hx.1.1 hx.1.2 hu hm hr
  exact hg.not_gt (hx.tail_pulse hp hw hh hz hr hs hi.2.1 hd hl)

end Patterns.Weighted.AxisFlow
