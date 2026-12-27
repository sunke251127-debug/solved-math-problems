import Patterns.DimerSignModel
import Patterns.DimerSignLength

/-!
# Two comparisons for each pair of tiling lengths

The middle degree is s+1. The outer terms use s and s+2.
Keeping the resulting differences separate makes the four
products of the boundary expansion explicit.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {a h t : ℤ}

theorem mixed_nonneg (N : ℤ) (s : ℕ) (a t : ℤ) : 0 ≤ mixed N s a t :=
  sub_nonneg.mpr (move N a t s (by decide : (0:ℤ) ≤ 1))

theorem part_step (hh : h=0 ∨ h=1) (N a t : ℤ) (s : ℕ) :
    convolve t (coef N s (a-1)) (coef N (s+2) (a+h+1)) ≤
      convolve t (coef N (s+1) (a-1)) (coef N (s+1) (a+h+1)) := by
  have he := move N (a-1) t s (show 0 ≤ h+2 by omega)
  rw [show a-1+(h+2)=a+h+1 by omega] at he
  exact he

theorem part_lower (ha : 0 ≤ a) (hh : h=0 ∨ h=1) (ht : t < a)
    (N : ℤ) (s : ℕ) : 0 ≤ part N s a h t :=
  sub_nonneg.mpr ((part_step hh N a t s).trans (lower ha hh ht N (s+1)))

theorem part_even (b : ℕ) (hh : h=0 ∨ h=1)
    (N : ℤ) (s : ℕ) : 0 ≤ part N s (2*(b:ℤ)) h (2*(b:ℤ)) :=
  sub_nonneg.mpr ((part_step hh N (2*(b:ℤ)) (2*(b:ℤ)) s).trans (even_top b hh N (s+1)))

end Patterns.Weighted.DimerSign
