import Patterns.AxisFlowRowFree

/-!
# From adjacent lengths to arbitrary pairs

For a positive coefficient at the earlier length, the
lagged ratio can only increase. Multiply out the two
adjacent inequalities before cancelling the common
positive coefficient. No division is needed at zeros.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

def Adjacent (s : ℕ) (F : Coeffs) : Prop :=
  ∀ i, 2 ≤ i → F (i+1)*(F (i-1)+F i) ≤
    2*(s:ℝ)*(F i*(unitPart ⊛ F) (i+1)-F (i+1)*(unitPart ⊛ F) i)

theorem Adjacent.chain (ht : Adjacent s F) (hf : Kernel F) (hm : Monotone F)
    (hi : 2 ≤ i) (hp : 0 < F i) (hij : i ≤ j) :
    ((j:ℝ)-i)*F j*(F (i-1)+F i) ≤
      2*(s:ℝ)*(F i*(unitPart ⊛ F) j-F j*(unitPart ⊛ F) i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hx := hf.cross (i-1) (j-1) 1 (by omega)
    rw [show i-1+1=i by omega,show j-1+1=j by omega] at hx
    apply le_of_mul_le_mul_left _ (hp.trans_le (hm hj))
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left (ht j (by omega)) hp.le,
      mul_le_mul_of_nonneg_left ih (hf.nn (j+1)),mul_le_mul_of_nonneg_left hx (hf.nn (j+1))]

theorem Adjacent.condition (ht : Adjacent s F) (hf : Kernel F) (hm : Monotone F)
    (h1 : F 1=0) : Condition s F := by
  intro i j hij
  rcases eq_or_lt_of_le hij with he|hl
  · subst j
    linarith only [swap_test s F i i]
  rcases (hf.nn i).eq_or_lt with hz|hp
  · have h0 (t : ℕ) (ht : t ≤ i) : F t=0 :=
      le_antisymm ((hm ht).trans hz.ge) (hf.nn _)
    apply test_small hf hz.symm (h0 _ (by omega))
    rw [← prefix_formula]
    exact sum_eq_zero fun t ht => h0 t (mem_range.mp ht).le
  have hi : 2 ≤ i := by
    by_contra! h
    have hx := hp.trans_le (hm (show i ≤ 1 by omega))
    exact hx.ne h1.symm
  have h : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hl)
  have hd := ht.chain hf hm hi hp hij
  rw [test_form _ hf.zero]
  linarith only [hd,mul_nonneg (mul_nonneg (by linarith only [h] : 0 ≤ (j:ℝ)-i-1) hp.le)
    (sub_nonneg.mpr (hm (Nat.sub_le j 1))),
    mul_nonneg (hf.nn j) (sub_nonneg.mpr (hm (Nat.sub_le i 1)))]

end RowNewton

end Patterns.Weighted.AxisFlow
