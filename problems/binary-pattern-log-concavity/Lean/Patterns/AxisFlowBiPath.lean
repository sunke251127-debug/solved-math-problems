import Patterns.AxisFlowBiPair

/-!
# All unmarked score rows at width four

Factor the path polynomial in its activity variable. Each factor
on the length side contributes a preserving diagonal. A possible
single extra ordinary step has a stable diagonal.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer PathSpectrum

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def plainRow (z : ℝ) (i : ℕ) : Series := diagonal (unmarked 4 z i)

theorem preserves_batch (hz : 0 ≤ z) {s : List ℝ} (hs : InRange s) :
    Preserver (diagonal (Dimer.batch 4 z s)) := by
  induction s with
  | nil =>
    rw [Dimer.batch,diagonal_empty]
    exact Stable.one.preserves
  | cons a s ih =>
    have ha := (hs a (by simp)).1
    have ht : InRange s := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    rw [Dimer.batch,diagonal_conv]
    exact (preserves_pair (mul_nonneg ha hz)).mul (ih ht)

theorem preserves_plain (hz : 0 ≤ z) (j : ℕ) : Preserver (plainRow z j) := by
  obtain ⟨s,hs,hl,he⟩ := path_split j
  have hh := preserves_batch hz hs
  rcases (show j=2*s.length ∨ j=2*s.length+1 by omega) with ht|ht
  · subst j
    rw [plainRow,unmarked,he,batch_eq]
    exact hh
  subst j
  rw [plainRow,unmarked,he,batch_plus,diagonal_conv]
  exact (stable_diagonal (step_kernel 4)).preserves.mul hh

theorem plain_zero (z : ℝ) : plainRow z 0=1 := by
  rw [plainRow,unmarked_zero,diagonal_empty]

theorem alpha_plain (hz : 0 ≤ z) (j : ℕ) : Good (alpha*plainRow z j) :=
  (preserves_plain hz j).good strong_alpha

theorem beta_plain (hz : 0 ≤ z) (j : ℕ) : Good (beta*plainRow z j) :=
  (preserves_plain hz j).good strong_beta

end Bi

end Patterns.Weighted.AxisFlow
