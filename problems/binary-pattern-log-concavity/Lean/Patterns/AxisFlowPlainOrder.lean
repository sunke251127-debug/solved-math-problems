import Patterns.AxisFlowRegular

/-!
# Adjacent orders for the plain sequence

At every index the next row lies between the present row
and the convolution of that row with a double tile. The two
inequalities propagate together.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {p : ℕ} {z : ℝ} {F G : Coeffs}

theorem plain_pair (h : RegularPairs p z) (hz : 0 ≤ z) (j : ℕ) :
    Precedes (unmarked p z j) (unmarked p z (j+1)) ∧
    Precedes (unmarked p z (j+1)) (domino p ⊛ unmarked p z j) := by
  induction j with
  | zero =>
    rw [unmarked_zero,unmarked_one,identity_right]
    refine ⟨?_,step_domino p⟩
    have hs : Smooth (parts unitPart 0) := Or.inl rfl
    simpa only [identity_right] using hs.extend (step_kernel p).nn
  | succ j ih =>
    have hs := plain_smooth h (j+1)
    rw [unmarked_next]
    exact ⟨mix_right (hs.extend (step_kernel _).nn) ih.2 hz,
      mix_left (hs.keep (step_domino _)) (retain ih.1 (domino_kernel _)) hz⟩

theorem free_bound (p : ℕ) (h : ∀ i, 0 ≤ F i) (i : ℕ) :
    (step p ⊛ F) i ≤ (p:ℝ)*(unitPart ⊛ F) i := by
  rw [convolve,convolve,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (h _)
  cases j with
  | zero => simp [(step_kernel p).zero,unitPart]
  | succ j =>
    rw [step_value,show unitPart (j+1) = 1 by simp [unitPart],mul_one]
    exact_mod_cast min_le_right j p

theorem diagonal_order (ho : Precedes F G) (hf : ∀ i, 0 ≤ F i) (hg : Smooth G)
    (p : ℕ) : Precedes (unitPart ⊛ F) (step p ⊛ G) := by
  have hu := retain ho unit_kernel
  have hv := hg.keep (unit_step_order p)
  intro i j hij
  have h₁ := convolve_nn unit_kernel.nn hf
  have h₂ := convolve_nn (step_kernel p).nn hg.nn
  rcases (convolve_nn unit_kernel.nn hg.nn i).eq_or_lt with he|he
  · have hx := free_bound p hg.nn i
    rw [← he,mul_zero] at hx
    rw [le_antisymm hx (h₂ i),mul_zero]
    exact mul_nonneg (h₁ _) (h₂ _)
  apply le_of_mul_le_mul_left _ he
  linarith only [mul_le_mul_of_nonneg_right (hu i j hij) (h₂ i),
    mul_le_mul_of_nonneg_left (hv i j hij) (h₁ i)]

theorem unit_domino (p : ℕ) : Precedes unitPart (domino p) := by
  intro i j hij
  cases i with
  | zero => simp [unitPart,(domino_kernel p).zero]
  | succ i =>
    obtain _|j := j
    · omega
    simp only [unitPart,Nat.succ_ne_zero,if_false,one_mul,domino_at]
    exact_mod_cast (by omega : i+1-p-1 ≤ j+1-p-1)

end Patterns.Weighted.AxisFlow
