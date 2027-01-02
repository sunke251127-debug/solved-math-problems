import Patterns.AxisFlowTiltRows

/-!
# A length minor from a single geometric distribution

No adjacent tilt needs to be solved. The location
of the conditional mean and two applications of
Pascal's identity give a strict length comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s i j n k a b : ℕ} {q M d t u v w x y z A B L U : ℝ}

variable {F : OffsetSum}

theorem Concentrated.length (h : Concentrated F n s q M v) :
    weightedRow F n (s+2)*weightedRow F (n+2) (s+2) <
      weightedRow F (n+1) (s+2)^2 := by
  have hp := h.next_pos
  have hq : 0 < weightedRow F (n+1) (s+1) := by
    rw [weighted_pascal]
    exact add_pos hp h.row_pos
  have ht : freeMean (weightedRow F n) (s+1) < freeMean (weightedRow F (n+1)) (s+1) :=
    sub_pos.mp (lt_of_lt_of_le (by norm_num) h.rise.1)
  rw [freeMean,freeMean,div_lt_div_iff₀ hp hq,firstMoment,firstMoment,mul_assoc,mul_assoc] at ht
  have hh := lt_of_mul_lt_mul_left ht (by positivity)
  rw [weighted_pascal F (n+1) (s+1),weighted_pascal F n (s+1)]
  rw [weighted_pascal F n (s+1)] at hh
  linarith only [hh]

theorem Tests.length {Z : ℝ} {m : Model Z} (h : Tests m p n i a s) :
    tier m p n i a (s+2)*tier m p (n+2) i a (s+2) < tier m p (n+1) i a (s+2)^2 := by
  obtain ⟨_,_,_,hh⟩ := h
  simpa only [cost_row] using hh.length

end Patterns.Weighted.AxisFlow
