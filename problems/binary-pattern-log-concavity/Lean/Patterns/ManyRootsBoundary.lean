import Patterns.ManyRootsBinomial
import Patterns.SpaceEdge

/-!
# Boundary multiplicities at zero and one dimer

A single Pascal identity combines the optional boundary term
with the main term. At one dimer an extra nonnegative summand
remains. It vanishes at the very first admissible length.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots
open Space

variable {p b s r j n S : ℕ}

theorem join (hb : b ≤ 1) (hj : 1 ≤ j) (hn : 1 ≤ n) :
    pick (n-b) j + b*pick (n-b) (j-1) = pick n j := by
  rcases (by omega : b=0 ∨ b=1) with h|h
  · simp [h]
  obtain _|j := j
  · omega
  obtain _|n := n
  · omega
  simp only [h,Nat.cast_one,one_mul,Nat.succ_sub_one,pick,Nat.choose_succ_succ,Nat.cast_add]
  exact add_comm _ _

theorem no_dimer (hp : 2 ≤ p) (hb : b ≤ 1) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hS : S < p) (hn : n=s+r+S) :
    term p b s n r 0 b = pick n (s+r) := by
  have h := edge (n:=n) hp hb hs hr (i:=0) (by omega) hS (by simpa using hn)
  rw [h,hn]
  simpa only [head,Nat.mul_zero,Nat.sub_zero,Nat.choose_zero_right,
    Nat.cast_one,one_mul,mul_one,pick] using
      (join (j:=s+r) (n:=s+r+S) hb (by omega) (by omega))

theorem head_one (hb : b ≤ 1) (hs : 1 ≤ s) (hr : 2 ≤ r) (S : ℕ) :
    head b s r 1 S =
      ((r-1-b:ℕ):ℝ)*pick (s+(r-2)+S) (s+(r-2)) +
      b*pick (s+(r-2)+S-b) (s+(r-2)) := by
  rw [← join (b:=b) (j:=s+(r-2)) (n:=s+(r-2)+S) hb (by omega) (by omega)]
  simp only [head,Nat.choose_one_right,Nat.mul_one,pick]
  rcases (by omega : b=0 ∨ b=1) with h|h
  · simp [h]
  simp only [h,Nat.cast_one,one_mul]
  rw [show r-1=(r-1-1)+1 by omega]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  ring

theorem on_edge (hp : 2 ≤ p) (hb : b ≤ 1) (hs : 1 ≤ s) (hr : 2 ≤ r)
    (hn : n=s+r+(p-2)) : term p b s n r 1 b = ((r-1-b:ℕ):ℝ) := by
  rw [edge (n:=n) hp hb hs (by omega : 1 ≤ r) (i:=1) (by omega) (S:=0) (by omega)
    (by simpa using hn),head_one hb hs hr]
  rw [Nat.add_zero,pick,Nat.choose_self,Nat.cast_one,mul_one]
  rcases (by omega : b=0 ∨ b=1) with h|h
  · simp [h]
  rw [h,pick,Nat.choose_eq_zero_of_lt (by omega : s+(r-2)-1 < s+(r-2)),
    Nat.cast_zero,mul_zero,add_zero]

theorem two_spare (hp : 3 ≤ p) (hb : b ≤ 1) (hs : 1 ≤ s) (hr : 2 ≤ r)
    (hn : n=s+r+p) :
    ((r-1-b:ℕ):ℝ)*pick (s+r) 2 ≤ term p b s n r 1 b := by
  rw [edge (n:=n) (by omega : 2 ≤ p) hb hs (by omega : 1 ≤ r) (i:=1) (by omega) (S:=2) hp
    (by rw [Nat.mul_one]; omega),head_one hb hs hr]
  have hh : pick (s+(r-2)+2) (s+(r-2)) = pick (s+r) 2 := by
    unfold pick
    rw [Nat.choose_symm_add,show s+(r-2)+2=s+r by omega]
  rw [hh]
  exact le_add_of_nonneg_right (by unfold pick; positivity)

end Patterns.Weighted.ManyRoots
