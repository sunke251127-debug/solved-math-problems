import Patterns.AxisFlowTiltConditional
import Patterns.AxisFlowDefect
import Patterns.AxisFlowSlots

/-!
# A lower bound on the change of mean with length

A single lattice step increases the conditional
free mean by at least three eighths. The estimate
only uses concentration at the shorter length and
one lower binomial order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s i j n k a b : ℕ} {q M d t u v w x y z A B L U : ℝ}

variable {F : OffsetSum}

theorem weighted_pascal (F : OffsetSum) (n s : ℕ) :
    weightedRow F (n+1) (s+1) = weightedRow F n (s+1)+weightedRow F n s := by
  rw [weightedRow,weightedRow,weightedRow,← map_add]
  congr 1
  funext a
  have he (k : ℕ) : shifted (n+1) k (a+1) = shifted n k a := by
    simp [shifted]
  simp only [Pi.add_apply,initial_slot (n+1) s a,he]

theorem Concentrated.bottom (h : Concentrated F n s q M v) :
    17/20*M ≤ freeMean (weightedRow F n) s ∧
      19/20*M ≤ freeMean (weightedRow F n) s+((s:ℝ)+1) := by
  have ht := (abs_le.mp h.location).1
  constructor <;> linarith only [ht,h.toTilt.large,h.toTilt.size]

theorem Concentrated.defect (h : Concentrated F n s q M v)
    (he : (1-y)*freeMean (weightedRow F n) s*
        (freeMean (weightedRow F n) s+((s:ℝ)+1)) = ((s:ℝ)+1)*spread (weightedRow F n) s) :
    3/8 ≤ y ∧ y ≤ 1 := by
  have hs : (256:ℝ) ≤ s := by exact_mod_cast h.order
  obtain ⟨hl,hu⟩ := h.bottom
  have hm := h.pos
  have hh := mul_le_mul hl hu (by positivity) (lt_of_lt_of_le (by positivity) hl).le
  have hp := lt_of_lt_of_le (by positivity) hh
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hh,he,h.variance,mul_le_mul_of_nonneg_right hs h.spread_nn,sq_nonneg M]
  apply le_of_mul_le_mul_right _ hp
  linarith only [he,mul_nonneg (by positivity : 0 ≤ (s:ℝ)+1) h.spread_nn]

theorem Concentrated.rise (h : Concentrated F n s q M v) :
    3/8 ≤ freeMean (weightedRow F (n+1)) (s+1)-freeMean (weightedRow F n) (s+1) ∧
    freeMean (weightedRow F (n+1)) (s+1)-freeMean (weightedRow F n) (s+1) ≤ 1 := by
  have ht := weighted_pascal F n s
  have hp : 0 < weightedRow F (n+1) (s+1) := by
    rw [ht]; exact add_pos h.next_pos h.row_pos
  exact h.defect (pascal_defect hp
    h.row_pos h.next_pos ht (weighted_pascal F n (s+1)))

end Patterns.Weighted.AxisFlow
