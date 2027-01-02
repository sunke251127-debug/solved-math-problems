import Patterns.AxisFlowPriceSum
import Patterns.AxisFlowLowerCases

/-!
# A row inequality for each pair of boundary choices

This sums the five pointwise inequalities without
a factor depending on the number of dimers. The
upper bound M is common to both center rows.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p k s n a b i j q w u v t d r : ℕ} {z : ℝ} {A B X : ℝ} {f g : ℕ → ℝ} {M : ℕ}

def slab (p n s r M : ℕ) (z : ℝ) :=
  ∑ i ∈ range (M+1), weigh z (part p n s r) i

def pairCeiling (p k : ℕ) (z : ℝ) := 174*dimerScale p k+19*z

theorem slab_tail (p n s : ℕ) (z : ℝ) (hr : r < 2*(M+1)) :
    weigh z (part p n s r) (M+1) = 0 := by
  rw [weigh,part_over hr,mul_zero]

theorem Strip.slab_prod (h : Strip p k s n a b) (hz : 0 ≤ z) (hm : k ≤ M) :
    dimerScale p k*(slab p n s a M z*slab p n (s+2) (b+1) M z) ≤
    pairCeiling p k z*(slab p n (s+1) (a+1) M z*slab p n (s+1) b M z) := by
  have ha := h.hi
  have hb := h.end_le
  unfold slab pairCeiling
  rw [← product_sum]
  apply le_trans _ (price_sum (dimerScale_nn p k) hz
    (weigh_nn hz (part_nn p n (s+1) (a+1))) (weigh_nn hz (part_nn p n (s+1) b))
    (slab_tail _ _ _ _ (by omega : a+1 < 2*(M+1)))
    (slab_tail _ _ _ _ (by omega : b < 2*(M+1))))
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  exact Moves.priced (h.related i j) hz (part_nn _ _ _ _) (part_nn _ _ _ _)

end Patterns.Weighted.AxisFlow
