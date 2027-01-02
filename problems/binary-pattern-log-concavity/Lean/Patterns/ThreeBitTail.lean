import Patterns.ThreeBitCap
import Patterns.ThreeBitBand

/-!
# A finite test excluding every later score

At fixed minimum score the cap strictly decreases on passing
the first odd index. A witness at or above this smaller cap
excludes the entire later tail at the same weight.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit
open Axis Filter Topology

variable {K : ℕ} {c d : Center} {z : ℝ}

theorem next_cap (hk : 2 ≤ K) :
    DimerSign.cap (firstOddAtLeast K+1) < top (firstOddAtLeast K) := by
  let j := firstOddAtLeast K
  have hj := odd_min hk
  have hl : j < firstOddAtLeast (j+1) := le_firstOddAtLeast (j+1)
  rw [DimerSign.cap,if_neg (by omega : ¬firstOddAtLeast K+1 ≤ 1)]
  exact (lower_index hl (best (firstOddAtLeast (j+1)))).trans_le
    (ceiling hj (firstOddAtLeast_odd K) _)

theorem above_cap (hc : d.p=1) (hd : firstOddAtLeast K < d.k) (hz : 0 < z)
    (hl : DimerSign.cap (firstOddAtLeast K+1) ≤ Excess.loss c z) :
    c.gap z < d.gap z := by
  have he := (DimerSign.cap_bound hc hd hz).trans_le hl
  exact neg_lt_neg_iff.mp ((div_lt_div_iff_of_pos_right hz).mp he)

theorem beyond (hk : 2 ≤ K) (hc : Chosen (firstOddAtLeast K) c) :
    ∀ᶠ z : ℝ in atTop, ∀ d : Center, d.p=1 → firstOddAtLeast K < d.k →
      c.gap z < d.gap z := by
  unfold Chosen at hc
  have hi := (hc.limit (firstOddAtLeast_odd K)).eventually_const_lt (next_cap hk)
  filter_upwards [hi,eventually_gt_atTop (0:ℝ)] with z h hz d hp hd
  exact above_cap hp hd hz h.le

end Patterns.Weighted.ThreeBit
