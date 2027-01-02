import Patterns.AxisFlowTailNarrow

/-!
# Removing centers of moderate activity from the first cutoffs

For bounded cutoffs the reference is negative
beyond the compact range. On long words the
linear-activity restriction can also be omitted.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem narrow_linear (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 123) (hc : c.fits P K)
    (hl : 4 ≤ c.p) (hw : c.p ≤ 54) (hh : 10^160 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 6000000000000*c.k) (hi : 0 < c.row z c.k) :
    reference P K z < c.gap z := by
  have hj := le_trans (by norm_num : 1000000000000000000 ≤ (10:ℕ)^160) hh
  rcases lt_or_ge z 1187800 with ha|ha
  · exact compact_score hp hk hc hw hj hz ha hi
  by_cases hs : LongWord c
  · have hm : (c.p:ℝ) ≤ 54 := by exact_mod_cast hw
    exact tail_long hp hk hc hl (by omega) (by omega) hz (by linarith only [ha,hm]) hs
  by_contra! hg
  have hn := four_positive hl hw hh (by linarith only [ha]) ht hs (supported hz hi hg)
  exact hg.not_gt ((tail_trial hp (hc.1.trans hw) hk hu ha).trans hn)

end Patterns.Weighted.AxisFlow
