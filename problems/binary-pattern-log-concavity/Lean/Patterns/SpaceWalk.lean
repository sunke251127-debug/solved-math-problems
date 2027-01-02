import Patterns.LongPatternBinomial

/-!
# Ordinary steps in a coefficient of fixed degree

After fixing the number of dimers, only ordinary steps remain.
In the width-p interval above the first possible length, each
step sum collapses to a single shifted binomial.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Finset

variable {p s n q a : ℕ}

def walk (p s n : ℕ) : ℕ → ℕ → ℝ
  | 0, a => shifted n s a
  | q+1, a => ∑ i ∈ range p, walk p s n q (a+i+1)

theorem shift_zero (h : n < a+s) : shifted n s a = 0 := by
  unfold shifted
  split
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  rfl

theorem pascal (n s a : ℕ) :
    shifted n s (a+1) = shifted n (s+1) a - shifted n (s+1) (a+1) := by
  by_cases ha : a+1 ≤ n
  · simp only [shifted,if_pos ha,if_pos (by omega : a ≤ n)]
    rw [show n-a = n-(a+1)+1 by omega,Nat.choose_succ_succ,Nat.cast_add]
    ring
  rw [shift_zero (by omega : n < a+1+s),shift_zero (by omega : n < a+(s+1)),
    shift_zero (by omega : n < a+1+(s+1)),sub_zero]

theorem telescope (p s n a : ℕ) :
    (∑ i ∈ range p, shifted n s (a+i+1)) =
      shifted n (s+1) a - shifted n (s+1) (a+p) := by
  simp only [pascal n s]
  exact (sum_range_sub' (fun i => shifted n (s+1) (a+i)) p).trans (by simp)

theorem walk_nn (p s n q a : ℕ) : 0 ≤ walk p s n q a := by
  induction q generalizing a with
  | zero => exact LongPattern.shift_nonnegative _ _ _
  | succ q ih => exact sum_nonneg fun _ _ => ih _

theorem near (h : n < a+s+q+p) :
    walk p s n q a = shifted n (s+q) a := by
  induction q generalizing a with
  | zero => rfl
  | succ q ih =>
    have he (i : ℕ) : walk p s n q (a+i+1) = shifted n (s+q) (a+i+1) := ih (a:=a+i+1) (by omega)
    rw [walk]
    simp only [he]
    rw [telescope,shift_zero (by omega : n < a+p+(s+q+1)),sub_zero,Nat.add_assoc]

theorem below (h : n < a+s+q) (p : ℕ) : walk p s n q a = 0 := by
  rw [near (by omega : n < a+s+q+p),shift_zero (by omega : n < a+(s+q))]

theorem walk_pos (hp : 1 ≤ p) (h : a+s+q ≤ n) :
    0 < walk p s n q a := by
  induction q generalizing a with
  | zero =>
    rw [walk,shifted,if_pos (by omega)]
    exact_mod_cast Nat.choose_pos (by omega : s ≤ n-a)
  | succ q ih =>
    rw [walk]
    exact sum_pos' (fun _ _ => walk_nn _ _ _ _ _) ⟨0,mem_range.mpr hp,ih (a:=a+0+1) (by omega)⟩

end Patterns.Weighted.Space
