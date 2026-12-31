import FiveRows

/-! A closed nearest-integer formula for the finite parameter list, with a proof that controls rounding in every residue class. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

def quota (m : ℕ) := ((m+3)*(m+3)+6)/12

theorem quota_add (m : ℕ) : quota (m+3)=quota m+(m+3)/2+1 := by
  have e : (m+3+3)*(m+3+3)=(m+3)*(m+3)+6*m+27 := by
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  have s : ((m+3)*(m+3)+6)%12=(((m+3)%12)*((m+3)%12)%12+6%12)%12 := by
    rw [Nat.add_mod ((m+3)*(m+3)) 6,Nat.mul_mod (m+3) (m+3) 12]
  have r : ∀ i : ℕ, i<12 → i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨
      i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  unfold quota
  rw [e]
  rcases r ((m+3)%12) (by omega) with h|h|h|h|h|h|h|h|h|h|h|h <;>
    rw [h] at s <;> omega

theorem rows_exact (m : ℕ) : (rows m).card=quota m := by
  match m with
  | 0 | 1 | 2 => rw [rows,line_card];decide
  | m+3 => rw [rows_add,rows_exact m,quota_add]

def rounded (n : ℕ) := (n*n+24)/48

theorem quota_closed (m : ℕ) : quota m=rounded (2*m+6) := by
  have e : (2*m+6)*(2*m+6)+24=4*((m+3)*(m+3)+6) := by
    rw [show 2*m+6=2*(m+3) by omega,Nat.mul_mul_mul_comm 2 (m+3) 2 (m+3)]
    omega
  unfold quota rounded
  rw [e]
  omega

end Shores.Five
end Hex.Honey
