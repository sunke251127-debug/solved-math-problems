import Patterns.AxisFlowFourCost
import Patterns.AxisFlowLeftCounts

/-!
# Moving one dimer to the upper neighbor

This transfer preserves the total number of dimers.
The cost includes both placement and composition factors.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p q w s k t v i j : ℕ}

theorem return_dimer (hp : 55 ≤ p) (hk : 278 ≤ k) (hi : j ≤ i) (hq : q+2 ≤ w)
    (hl : k ≤ 2*(q+i+2)) (hr : w+j+3 ≤ k+2)
    (hs : 25*(s+1+w) ≤ 51*s) (hv : 51*t+26*(p-4) ≤ 25*v)
    (ht : 25*(v+(s+1)+1) ≤ 18*p*(s+1+1)) :
    piece p s q (i+1) t * piece p (s+2) (w+3) j (v+(p-4)) ≤
    85*(piece p (s+1) (q+3) i (t+(p-4))*piece p (s+1) w (j+1) v) := by
  have hn := left_counts hk hi hq hl hr
  have hc := four_cost hp q hs hv ht
  have he := mul_le_mul hn hc
    (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _))
    (mul_nonneg (by norm_num) (mul_pos (placements_pos _ _) (placements_pos _ _)).le)
  have hh := mul_nonneg (piece_nn p (s+1) (q+3) i (t+(p-4))) (piece_nn p (s+1) w (j+1) v)
  unfold piece at hh ⊢
  linarith! only [he,hh]

end Patterns.Weighted.AxisFlow
