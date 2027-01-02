import Patterns.ExcessPlain

/-!
# Separating the initial boundary term

After removing the optional boundary block, both remaining
sums are copies of the same plain row, with adjacent indices.
The identity includes the one-step and two-step initial cases.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Finset

variable {Z : ℝ} (w : Model Z)

theorem row_step (s n r a : ℕ) :
    row w 1 s n (r+2) a = row w 1 s n (r+1) (a+1) + w.z * row w 1 s n r (a+1) := by
  rw [row,sum_range_one,Nat.add_zero]

theorem row_one (s n a : ℕ) :
    row w 1 s n 1 a = shifted n s (a+1) + w.boundary * shifted n s a := by
  rw [row,sum_range_one,Nat.add_zero]

theorem expand (s n r a : ℕ) :
    row w 1 s n (r+1) a =
      plain w.z s n (r+1) a + w.boundary * plain w.z s n r a := by
  induction r using Nat.twoStepInduction generalizing a with
  | zero => rw [row_one,plain_one,plain_zero]
  | one =>
    rw [row_step,row_one,row,step,plain_one,plain_one,plain_zero]
    ring
  | more r ih ih' =>
    rw [row_step,ih',ih,step w.z s n (r+1) a,step w.z s n r a]
    ring

theorem expand_pos {r : ℕ} (hr : 1 ≤ r) (s n a : ℕ) :
    row w 1 s n r a =
      plain w.z s n r a + w.boundary * plain w.z s n (r-1) a := by
  obtain ⟨t,rfl⟩ : ∃ t, r=t+1 := ⟨r-1,by omega⟩
  rw [Nat.add_sub_cancel,expand]

theorem too_short (z : ℝ) {r s n a : ℕ} (h : 2*n < 2*a+r+2*s) :
    plain z s n r a = 0 := by
  unfold plain
  apply sum_eq_zero
  intro i hi
  rcases lt_or_ge r (2*i) with ht|ht
  · exact term_out _ _ _ _ ht
  have hh : n < a+(r-i)+s := by omega
  rw [term,shifted]
  split
  · rw [Nat.choose_eq_zero_of_lt (by omega : n-(a+(r-i)) < s),Nat.cast_zero,mul_zero]
  exact mul_zero _

end Patterns.Weighted.Excess
