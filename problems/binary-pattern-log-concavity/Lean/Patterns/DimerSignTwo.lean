import Patterns.DimerSignTop
import Patterns.DimerSignModel

/-!
# One and two contributing pairs at the upper boundary

Irrespective of the boundary multiplier, a nonzero entry uses
at most half the available steps in dimers. At degree 2l-1 of an
even row, only two pairs in the square and one pair of neighbors
remain.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {N a i l : ℤ} {s : ℕ} {e : ℝ} {f : ℤ → ℝ}

theorem block_bounds (hi : block N s a e i ≠ 0) : 0 ≤ i ∧ 2*i ≤ a := by
  by_contra h
  rw [block,coef_out _ _ (by omega : i < 0 ∨ a < 2*i),
    coef_out _ _ (by omega : i < 0 ∨ a-1 < 2*i),mul_zero,add_zero] at hi
  exact hi rfl

theorem block_nonneg (N : ℤ) (s : ℕ) (a i : ℤ) (he : 0 ≤ e) :
    0 ≤ block N s a e i :=
  add_nonneg (coef_nonneg _ _ _ _) (mul_nonneg he (coef_nonneg _ _ _ _))

theorem two_terms (hl : 1 ≤ l) (hf : ∀ i, f i ≠ 0 → i ≤ l) :
    convolve (2*l-1) f f = 2 * f (l-1) * f l := by
  have hs : ({l-1,l} : Finset ℤ) ⊆ Icc 0 (2*l-1) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_Icc]
    omega
  unfold convolve
  rw [← sum_subset hs]
  · rw [sum_insert (by simp),sum_singleton,show 2*l-1-(l-1)=l by omega,
      show 2*l-1-l=l-1 by omega]
    ring
  intro i _ hi
  simp only [mem_insert,mem_singleton] at hi
  by_cases hx : f i = 0
  · rw [hx,zero_mul]
  have hu := hf i hx
  have hy : f (2*l-1-i)=0 := by
    by_contra hh
    have := hf _ hh
    omega
  rw [hy,mul_zero]

theorem two_pairs (N : ℤ) (s : ℕ) (e : ℝ) (hl : 1 ≤ l) :
    detAt N s (2*l) e (2*l-1) =
      2 * block N (s+1) (2*l) e (l-1) * block N (s+1) (2*l) e l -
      block N s (2*l-1) e (l-1) * block N (s+2) (2*l+1) e l := by
  rw [detAt,two_terms hl]
  · rw [last_pair (show 0 ≤ l-1 by omega) (show 0 ≤ l by omega)
      (show 2*l-1=l-1+l by omega)]
    · intro i hi
      have := (block_bounds hi).2
      omega
    intro i hi
    have := (block_bounds hi).2
    omega
  intro i hi
  have := (block_bounds hi).2
  omega

end Patterns.Weighted.DimerSign
