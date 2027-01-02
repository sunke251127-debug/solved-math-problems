import Patterns.AxisFlowSpeedScale
import Patterns.AxisFlowDilationWord
import Patterns.AxisFlowWordRow

/-!
# An adjacent count inequality in the original variables

No cutoff or upper bound on the weight is required.
Both counts in the assertion use the same score and
the same orientation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

theorem budget_words (hn : 1 ≤ n) (hz : 0 ≤ z) (hs : 2 ≤ orderAt c) :
    0 ≤ budgetAt c.p (n+1) (orderAt c) (slotsAt c) (offset c)
      (counts c z (n+1) c.k) (counts c z n c.k) +
        (c.p:ℝ)/2*counts c z (n+1) c.k := by
  have hb := budget_mix c.p (n+1) (slotsAt c) (offset c) hs hz
    (Nat.cast_nonneg (α:=ℝ) (boundary c))
  have he : mix main (boundary c) c.p (n+1) (orderAt c) (slotsAt c) (offset c+1) z =
      atLength main c n c.k z := by
    simp only [mix,front,move,atLength,orderAt,slotsAt]
  rw [he,at_count c hn _ hz] at hb
  rw [← at_count c (by omega : 1 ≤ n+1) c.k hz]
  exact hb

theorem speed_counts (hn : 1 ≤ n) (hz : 0 ≤ z) (hk : 132 ≤ c.k)
    (hl : 4*(n-offset c) ≤ 3*(slotsAt c*c.p)) :
    21/10*counts c z (n+1) c.k ≤ (c.p:ℝ)*(counts c z (n+1) c.k-counts c z n c.k) := by
  obtain ⟨hr,hs,hu⟩ := slot_range c
  have ht : 4*((↑(n+1:ℕ) : ℝ)-offset c) ≤ 3*(slotsAt c:ℝ)*c.p+4 := by
    have he : 4*(↑(n+1:ℕ) : ℝ) ≤ 3*(slotsAt c:ℝ)*c.p+4+4*(offset c:ℝ) := by
      rw [mul_assoc]
      exact_mod_cast (show 4*(n+1) ≤ 3*(slotsAt c*c.p)+4+4*offset c by omega)
    linarith only [he]
  have hf : 0 ≤ counts c z (n+1) c.k :=
    (resize c (n+1) (by omega)).row_nonneg _ hz
  exact speed_le c.hp (by omega : 132 ≤ orderAt c) (by omega) ht hf
    (budget_words hn hz (by omega))

end Patterns.Weighted.AxisFlow
