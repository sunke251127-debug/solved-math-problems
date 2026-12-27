import Patterns.SpaceSupport

/-!
# A walk with less than two full widths of slack

The first inclusion-exclusion correction is exact in this band.
A shifted Pascal sum telescopes, and the twice-shifted endpoint
has insufficient length. No evaluation of a word automaton is needed.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots
open Space Finset

variable {p s n q r a : ℕ}

theorem one_correction (h : n < a+s+q+2*p) :
    walk p s n q a =
      shifted n (s+q) a - q * shifted n (s+q) (a+p) := by
  induction q generalizing a with
  | zero => simp [walk]
  | succ q ih =>
    have he (i : ℕ) : walk p s n q (a+i+1) = shifted n (s+q) (a+i+1)
        - q * shifted n (s+q) (a+p+i+1) := by
      rw [ih (a:=a+i+1) (by omega),show a+i+1+p=a+p+i+1 by omega]
    rw [walk]
    simp only [he]
    rw [sum_sub_distrib,← mul_sum,telescope,telescope,
      shift_zero (by omega : n < a+p+p+(s+q+1)),
      Nat.cast_succ,Nat.add_assoc s q 1]
    ring

def bin (n i : ℕ) := n.descFactorial i / i.factorial

theorem bin_eq (n i : ℕ) : bin n i = n.choose i :=
  (Nat.choose_eq_descFactorial_div_factorial _ _).symm

def move (n s a : ℕ) := if a ≤ n then bin (n-a) s else 0

theorem move_eq (n s a : ℕ) : (move n s a : ℝ) = shifted n s a := by
  unfold move shifted
  split <;> simp [bin_eq]

def straight (p s n q a : ℕ) : ℤ :=
  (move n (s+q) a : ℤ) - q * (move n (s+q) (a+p) : ℤ)

theorem straight_eq (h : n < a+s+q+2*p) :
    (straight p s n q a : ℝ) = walk p s n q a := by
  rw [one_correction h,straight]
  push_cast
  rw [move_eq,move_eq]

def piece (p s n r i a : ℕ) : ℤ :=
  bin (r-i) i * straight p s n (r-2*i) (a+i*p)

theorem piece_eq (hp : 2 ≤ p) (h : n < a+s+r+2*p) (i : ℕ) :
    (piece p s n r i a : ℝ) = core p s n r i a := by
  have hc : n < a+i*p+s+(r-2*i)+2*p := by
    have ht := Nat.mul_le_mul_left i hp
    rw [Nat.mul_comm i 2] at ht
    omega
  rw [piece,core]
  push_cast
  rw [bin_eq,straight_eq hc]

end Patterns.Weighted.ManyRoots
