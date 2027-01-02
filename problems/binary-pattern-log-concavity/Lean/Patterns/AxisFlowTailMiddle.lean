import Patterns.AxisFlowTailTrial

/-!
# Uniform exclusion for actual widths from 18 through 54

The compact comparison and the test at zero
overlap. For large weights all possible
exceptions must be short words with activity
above a linear function of the actual score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_middle (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 123) (hc : c.fits P K)
    (hl : 18 ≤ c.p) (hw : c.p ≤ 54) (hh : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z/(c.p:ℝ)^2 ≤ 20000000*c.k) (hi : 0 < c.row z c.k) :
    reference P K z < c.gap z := by
  rcases lt_or_ge z 1187800 with he|he
  · exact compact_score hp hk hc hw hh hz he hi
  by_cases hs : LongWord c
  · have hm : (c.p:ℝ) ≤ 54 := by exact_mod_cast hw
    exact tail_long hp hk hc (by omega) (by omega) (by omega) hz (by linarith only [he,hm]) hs
  by_contra! hg
  have hn := tail_positive hl hw hh (by linarith only [he]) ht hs (supported hz hi hg)
  exact hg.not_gt ((tail_trial hp (hc.1.trans hw) hk hu he).trans hn)

theorem tail_eighteen (hp : 1 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hc : c.fits P K) (hl : 18 ≤ c.p) (hh : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z/(c.p:ℝ)^2 ≤ 20000000*c.k) (hi : 0 < c.row z c.k) :
    reference P K z < c.gap z := by
  rcases lt_or_ge c.p 55 with he|he
  · exact tail_middle hp hk hu hc hl (by omega) hh hz ht hi
  have hj := odd_le_succ K
  have hr : (firstOddAtLeast K+1)*P ≤ max 11556 (90*(P+35)) :=
    le_max_of_le_left ((Nat.mul_le_mul (by omega : firstOddAtLeast K+1 ≤ 125) hw).trans
      (by decide))
  exact tail_region hp hk hr hc he hh hz hi

end Patterns.Weighted.AxisFlow
