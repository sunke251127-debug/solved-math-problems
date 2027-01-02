import Patterns.ExcessParameter

/-!
# Positive support at every admissible three-step comparison

Choose as many dimers as possible in the middle row. When the
right neighbor fits, that single positive term suffices for the
middle count, even in the presence of the boundary correction.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Finset Axis Joint

variable {c : Center} {r s n a : ℕ} {z : ℝ}

theorem nonneg (hz : 0 ≤ z) (s n r a i : ℕ) : 0 ≤ term z s n r a i := by
  unfold term shifted
  split <;> positivity

theorem plain_nonneg (hz : 0 ≤ z) (s n r a : ℕ) : 0 ≤ plain z s n r a :=
  sum_nonneg fun i _ => nonneg hz _ _ _ _ i

theorem supported (hz : 0 < z) (ht : 2*a+r+2*s+1 ≤ 2*n) :
    0 < plain z s n r a := by
  unfold plain
  apply sum_pos'
  · exact fun i _ => nonneg hz.le _ _ _ _ i
  refine ⟨r/2,mem_range.mpr (by omega),?_⟩
  rw [term,shifted,if_pos (by omega)]
  have h₁ : 0 < ((r-r/2).choose (r/2):ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r/2 ≤ r-r/2)
  have h₂ : 0 < ((n-(a+(r-r/2))).choose s:ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : s ≤ n-(a+(r-r/2)))
  positivity

theorem support (hp : c.p=1) (hz : 0 < z) (hm : 3 ≤ excess c) :
    0 < c.row z c.k := by
  have he : offset c ≤ 1 := by unfold offset; split <;> omega
  have hr : 1 ≤ R c c.k := c.hk.trans (Nat.le_add_right _ _)
  have ht : 2*offset c+R c c.k+2*S c c.k+1 ≤ 2*c.n := by
    unfold excess at hm
    omega
  rw [row_eq hp hz.le,expand_pos _ hr]
  exact add_pos_of_pos_of_nonneg (supported hz ht)
    (mul_nonneg (c.atWeight z hz.le).model.hb (plain_nonneg hz.le _ _ _ _))

end Patterns.Weighted.Excess
