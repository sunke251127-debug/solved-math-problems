import Patterns.RecoveryBracket
import Patterns.RecoveryFlatOdd

/-!
# The left count when the middle row has degree zero

For row shift zero the upper half of the Pascal bracket suffices.
With row shift one the boundary is present. Keeping its exact
coefficient avoids losing the small scores.
-/

noncomputable section
namespace Patterns.Weighted.Recovery
open Axis Joint

variable {k v : ℕ} {c : Center}

theorem boundary_left (hk : 2 ≤ k) (hv : v ≤ 1) :
    Space.number 1 (k-1) k 1 v =
      if v=0 then k-2 else line k+(k-1) := by
  have ht : k-1+(k-2*1)=2*k-3 := by omega
  simp only [Space.number,ht,Nat.choose_one_right,one_mul,show k-1-1=k-2 by omega]
  rcases (by omega : v=0 ∨ v=1) with h|h
  · rw [h,if_pos rfl,Nat.add_zero,Nat.choose_eq_zero_of_lt (by omega : 2*k-3-1 < 2*k-3),
      Nat.choose_self,mul_zero,mul_one,zero_add]
  rw [h,if_neg (by decide),Nat.add_sub_cancel,Nat.choose_self,mul_one,
    Nat.choose_symm (by omega : 1 ≤ 2*k-3),Nat.choose_one_right,line,Nat.add_comm]

def total (c : Center) := c.k+degreeShift c+(c.k+rowShift c)

theorem total_cases (c : Center) : total c = 2*c.k ∨ total c = 2*c.k+1 := by
  cases hb : c.base <;> cases hs : c.start <;>
    simp [total,degreeShift,rowShift,hb,hs] <;> omega

theorem row_one (h : rowShift c = 1) :
    degreeShift c = 0 ∧ boundary c = 1 ∧ total c = 2*c.k+1 := by
  cases hb : c.base <;> cases hs : c.start <;>
    simp [rowShift,degreeShift,boundary,total,hb,hs] at h ⊢ <;> omega

theorem left_one (hk : 2 ≤ c.k) (hv : v ≤ 1) (h : rowShift c = 1) :
    Space.left c 0 v = if v=0 then c.k-2 else line c.k+(c.k-1) := by
  obtain ⟨hd,he,_⟩ := row_one h
  rw [Space.left,Space.countAt,h,hd,he,Nat.add_zero,show c.k-1+1=c.k by omega]
  exact boundary_left hk hv

theorem left_zero (hk : 3 ≤ c.k) (h : rowShift c = 0) (v : ℕ) :
    Space.left c 0 v ≤ (c.k-2)*ways (total c-4) v := by
  have he := (bracket (s:=c.k-1+degreeShift c) (r:=c.k-1+rowShift c) (i:=1)
    (Space.boundary_le c) (by omega) v).2
  rw [Nat.choose_one_right,show c.k-1+rowShift c-1=c.k-2 by omega,
    show c.k-1+degreeShift c+(c.k-1+rowShift c-2*1)=total c-4 by unfold total; omega] at he
  exact he

theorem left_first (hk : 3 ≤ c.k) : Space.left c 0 0 ≤ c.k-2 := by
  have hr := (shifts c).1
  rcases (by omega : rowShift c=0 ∨ rowShift c=1) with h|h
  · simpa [ways] using left_zero hk h 0
  rw [left_one (by omega) (show 0 ≤ 1 by decide) h,if_pos rfl]

theorem left_second (hk : 3 ≤ c.k) : Space.left c 0 1 ≤ allowance c.k (total c) := by
  have hr := (shifts c).1
  rcases (by omega : rowShift c=0 ∨ rowShift c=1) with h|h
  · have hl := left_zero hk h 1
    have ht := total_cases c
    rw [ways,Nat.choose_succ_self_right,show total c-4+1=total c-3 by omega] at hl
    rcases ht with he|he
    · rw [allowance,if_pos he,line]
      exact hl.trans (Nat.mul_le_mul_left _ (by omega))
    rw [allowance,if_neg (by omega),line]
    calc
      _ ≤ _ := hl
      _ = (c.k-2)*(2*c.k-3+1) := by rw [show total c-3=2*c.k-3+1 by omega]
      _ ≤ _ := by rw [Nat.mul_add,Nat.mul_one]; omega
  have ht := (row_one h).2.2
  rw [left_one (by omega) le_rfl h,if_neg (by decide),allowance,if_neg (by omega)]

end Patterns.Weighted.Recovery
