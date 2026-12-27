import Patterns.AxisFlowProductOrder

/-!
# Regularity through the path polynomial

Factorization is in the activity variable. After homogenization
each quadratic pair of slots becomes a factor in the length
convolution. No upper bound is imposed on the activity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer PathSpectrum
local infixr:67 " ⊛ " => convolve

variable {p : ℕ} {z : ℝ}

theorem batch_smooth (h : RegularPairs p z) {s : List ℝ} (hs : InRange s) :
    Smooth (batch p z s) := by
  induction s with
  | nil => exact Or.inl rfl
  | cons a s ih =>
    have hh := hs a (by simp)
    have ht : InRange s := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    exact Or.inr ((ih ht).right (h a hh.1 hh.2))

theorem plain_smooth (h : RegularPairs p z) (j : ℕ) : Smooth (unmarked p z j) := by
  obtain ⟨s,hs,hl,he⟩ := path_split j
  have hh := batch_smooth h hs
  rcases (show j=2*s.length ∨ j=2*s.length+1 by omega) with ht|ht
  · subst j
    rw [unmarked,he,batch_eq]
    exact hh
  subst j
  rw [unmarked,he,batch_plus]
  exact Or.inr (hh.right (step_kernel _))

theorem step_domino (p : ℕ) : Precedes (step p) (domino p) := by
  intro i j hij
  rcases le_or_gt i (p+1) with hi|hi
  · rw [domino_at,show i-p-1=0 by omega,Nat.cast_zero,mul_zero]
    exact mul_nonneg ((step_kernel _).nn i) (domino_nn _ _)
  obtain _|i := i
  · omega
  obtain _|j := j
  · omega
  rw [step_value,step_value,min_eq_right (by omega),min_eq_right (by omega)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [domino_at,domino_at]
  exact_mod_cast (by omega : i+1-p-1 ≤ j+1-p-1)

end Patterns.Weighted.AxisFlow
