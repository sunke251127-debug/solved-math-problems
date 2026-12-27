import Patterns.AxisFlowPairKernels

/-!
# Likelihood-ratio comparisons allowing zero free legs

The empty product is supported at length zero. Other kernels
vanish there. Both cases can be used as common factors.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {F G A B : Coeffs}

def Smooth (F : Coeffs) : Prop := F = parts unitPart 0 ∨ Kernel F

theorem Smooth.nn (h : Smooth F) (i : ℕ) : 0 ≤ F i := by
  rcases h with rfl|h
  · exact free_nn 0 i
  exact h.nn i

theorem Smooth.right (h : Smooth F) (ha : Kernel A) : Kernel (A ⊛ F) := by
  rcases h with rfl|h
  · rwa [identity_right]
  exact ha.product h

theorem Smooth.keep (h : Smooth F) (ha : Precedes A B) : Precedes (A ⊛ F) (B ⊛ F) := by
  rcases h with rfl|h
  · rwa [identity_right,identity_right]
  exact ha.product h

theorem Smooth.extend (h : Smooth F) (ha : ∀ i, 0 ≤ A i) : Precedes F (A ⊛ F) := by
  intro i j hij
  rcases h with rfl|h
  · rw [identity_right]
    rcases eq_or_lt_of_le hij with rfl|h
    · exact le_rfl
    rw [show parts unitPart 0 j=0 by simp [parts,show j ≠ 0 by omega],zero_mul]
    exact mul_nonneg (free_nn _ _) (ha _)
  rw [mul_comm (F i)]
  simp only [convolve,mul_sum,sum_mul]
  refine le_trans (b:=∑ a ∈ range (i+1), A a*F (j-a)*F i) ?_ ?_
  · apply sum_le_sum
    intro a _
    rw [mul_left_comm,mul_assoc (A a),mul_comm (F (j-a)) (F i)]
    exact mul_le_mul_of_nonneg_left (h.to_delay a i j hij) (ha a)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega : i+1 ≤ j+1))
    (fun a _ _ => mul_nonneg (mul_nonneg (ha _) (h.nn _)) (h.nn _))

theorem retain (ho : Precedes F G) (ha : Kernel A) : Precedes (A ⊛ F) (A ⊛ G) := by
  rw [Length.comm A,Length.comm A]
  exact ho.product ha

theorem peak (ho : Precedes F G) (ha : ∀ i, 0 ≤ A i) (n : ℕ) :
    F n*(A ⊛ G) n ≤ (A ⊛ F) n*G n := by
  simp only [convolve,mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm,mul_assoc (A i)]
  exact mul_le_mul_of_nonneg_left (ho (n-i) n (Nat.sub_le _ _)) (ha i)

end Patterns.Weighted.AxisFlow
