import IntegerBasis

/-! Numerical comparisons for the exceptional region. The number
of even branches is unrestricted in these tests. -/
namespace Hex.Honey.Branch

def face (odd high : Bool) : Vec :=
  if odd then Y high.toNat 0 else Z high.toNat 0

def baseWeight (c y x : ℕ) := 56^(c-y)*696^y*14^x

theorem ok_seventh (h d b : Bool) : (face h d).off ≤ 7*(face h d).get b := by
  revert h d b
  decide

theorem two_rebates (h j b c : Bool) :
    let A := (face true h).off*(face true j).off
    7*A ≤ 7*((face true h).get b*(face true j).get c)+
      (if b then 6*A else 0)+(if c then 6*A else 0) := by
  revert h j b c
  decide +kernel

theorem four_odd (y : ℕ) (p : y ≤ 4) : 2*(Y y 2).sum < 6*baseWeight 4 y 0 := by
  have : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem two_odd (y : ℕ) (p : y ≤ 2) : 7*(2*(Y y 1).sum) < 140*baseWeight 2 y 0 := by
  have : y=0 ∨ y=1 ∨ y=2 := by omega
  rcases this with rfl|rfl|rfl <;> decide +kernel

theorem slow (n k : ℕ) : (Y (k+1) n).sum ≤ 14*(Y k n).sum := by
  rw [Y,Y,Z]
  simp only [M,E,Vec.sum]
  omega

theorem two_odd_extra (x y : ℕ) (p : y ≤ 2) (n : 1 ≤ x) :
    7*(2*(Y (y+x) 1).sum) < 111*baseWeight 2 y x := by
  induction x,n using Nat.le_induction with
  | base =>
    have : y=0 ∨ y=1 ∨ y=2 := by omega
    rcases this with rfl|rfl|rfl <;> decide +kernel
  | succ k _ ih =>
    have z : baseWeight 2 y (k+1)=baseWeight 2 y k*14 := by
      rw [baseWeight,baseWeight,pow_succ,← mul_assoc]
    rw [← add_assoc,z]
    have := slow 1 (y+k)
    omega

theorem wide_price (x : ℕ) (p : 2 ≤ x) : 2*(Y x 0).sum < 108*14^x := by
  induction x,p using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have := slow 0 k
    rw [pow_succ]
    omega

end Hex.Honey.Branch
