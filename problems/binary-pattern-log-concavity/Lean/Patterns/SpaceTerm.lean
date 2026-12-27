import Patterns.SpaceCore

/-!
# Adding the optional boundary step

The boundary contributes once, at the same initial shift as the
ordinary term. It disappears whenever the row is fully occupied
by dimers.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Finset

variable {r i : ℕ}

def term (p b s n : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, i, a => core p s n 0 i a
  | r+1, i, a => core p s n (r+1) i a + b * core p s n r i a

theorem term_over (h : r < 2*i) (p b s n a : ℕ) : term p b s n r i a = 0 := by
  cases r with
  | zero => exact over h _ _ _ _
  | succ r => rw [term,over h,over (by omega : r < 2*i),mul_zero,zero_add]

theorem term_diag (p b s n i a : ℕ) :
    term p b s n (2*i) i a = shifted n s (a+i*p) := by
  cases i with
  | zero => simp [term,core,walk]
  | succ i =>
    rw [Nat.mul_succ,term,over (by omega : 2*i+1 < 2*(i+1)),mul_zero,add_zero,
      show 2*i+1+1 = 2*(i+1) by ring,diag]

theorem term_zero (p b s n r a : ℕ) :
    term p b s n (r+2) 0 a = ∑ j ∈ range p, term p b s n (r+1) 0 (a+j+1) := by
  rw [term,core_zero p s n (r+1) a,core_zero p s n r a,mul_sum]
  simp only [term,sum_add_distrib]

theorem term_step (p b s n r i a : ℕ) :
    term p b s n (r+2) (i+1) a =
      (∑ j ∈ range p, term p b s n (r+1) (i+1) (a+j+1)) + term p b s n r i (a+p) := by
  cases r with
  | zero =>
    rw [term,core_step,over (by omega : 1 < 2*(i+1)),mul_zero,add_zero]
    simp only [term,over (by omega : 1 < 2*(i+1)),over (by omega : 0 < 2*(i+1)),
      mul_zero,add_zero]
  | succ r =>
    rw [term,core_step p s n (r+1),core_step p s n r,mul_add,mul_sum]
    simp only [term,sum_add_distrib]
    ring

theorem term_low (p b s n a : ℕ) :
    term p b s n 0 0 a = shifted n s a := by rw [term,start,walk]

theorem term_one (p b s n a : ℕ) :
    term p b s n 1 0 a =
      (∑ i ∈ range p, shifted n s (a+i+1)) + b * shifted n s a := by
  simp only [term,start,walk]

end Patterns.Weighted.Space
