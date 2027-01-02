import Patterns.AxisFlowPairGrowth

/-!
# All nonnegative weights at the two shortest nontrivial lengths

A pair of slots has a log-concave length sequence at p = 2, 3.
After six steps its coefficients have constant difference.
The active parameter is arbitrary, including zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {p n : ℕ} {z : ℝ}

theorem pair_early (hp : p=2 ∨ p=3) (hn : 1 ≤ n) (hu : n ≤ 6) (hz : 0 ≤ z) :
    pair p z n * pair p z (n+2) ≤ pair p z (n+1)^2 := by
  rcases hp with rfl|rfl <;> interval_cases n <;>
    norm_num [pair,domino_at,convolve,sum_range_succ,step_value,(step_kernel _).zero] <;>
    nlinarith [sq_nonneg z]

theorem short_kernel (hp : p=2 ∨ p=3) (hz : 0 ≤ z) : Kernel (pair p z) := by
  apply monotone_kernel (pair_increases p hz)
  · simp [pair,convolve,(step_kernel p).zero,(domino_kernel p).zero]
  intro n hn
  rcases le_or_gt n 6 with hu|hu
  · exact pair_early hp hn hu hz
  have he := pair_affine (by omega : 2*p < n) z
  rw [show pair p z (n+2) = 2*pair p z (n+1)-pair p z n by linarith only [he]]
  linarith only [sq_nonneg (pair p z (n+1)-pair p z n)]

def RegularPairs (p : ℕ) (z : ℝ) :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 4 → Kernel (pair p (a*z))

theorem regular_pairs (hp : p=2 ∨ p=3) (hz : 0 ≤ z) : RegularPairs p z :=
  fun _ ha _ => short_kernel hp (mul_nonneg ha hz)

end Patterns.Weighted.AxisFlow
