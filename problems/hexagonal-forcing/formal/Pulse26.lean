import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Card

/-! Two integer recurrences. They have determinant one after
removing the factor two from each step of the transfer at one. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

def F : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => 26*F (n+1)-F n

def U : ℕ → ℤ
  | 0 => 1
  | 1 => 29
  | n+2 => 26*U (n+1)-U n

theorem F_step (j : ℕ) : F (j+2)=26*F (j+1)-F j := by rw [F]
theorem U_step (j : ℕ) : U (j+2)=26*U (j+1)-U j := by rw [U]

theorem F_size (n : ℕ) : 0≤F n ∧ 25*F n≤F (n+1) ∧ 0<F (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [F_step]
    omega

theorem U_size (n : ℕ) : 0<U n ∧ 25*U n≤U (n+1) ∧ U (n+1)≤29*U n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [U_step]
    omega

theorem F_pos (h : 0<n) : 0<F n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact (F_size n).2.2

theorem U_pos (n : ℕ) : 0<U n := (U_size n).1

theorem F_mono : StrictMono F := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := F_size n
  omega

theorem U_mono : StrictMono U := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := U_size n
  omega

private theorem add_formula (v : ℕ → ℤ) (s : ∀ n, v (n+2)=26*v (n+1)-v n) (n j : ℕ) :
    v (n+(j+1))=v (n+1)*F (j+1)-v n*F j := by
  induction j using Nat.twoStepInduction with
  | zero => rw [show F 1=1 from rfl,show F 0=0 from rfl];ring
  | one => rw [s n,show F 1=1 from rfl,show F 2=26 from rfl];ring
  | more j p q =>
    rw [show n+(j+2+1)=n+(j+1)+2 by omega,s,F_step (j+1),F_step j]
    rw [show n+(j+1)+1=n+(j+1+1) by omega,q,p,show j+1+1=j+2 from rfl,F_step j]
    ring

theorem U_add (n j : ℕ) : U (n+(j+1))=U (n+1)*F (j+1)-U n*F j :=
  add_formula U U_step n j

theorem F_add (n j : ℕ) : F (n+(j+1))=F (n+1)*F (j+1)-F n*F j :=
  add_formula F F_step n j

theorem U_fund (j : ℕ) : U j=F (j+1)+3*F j := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j p q =>
    rw [U_step,p,q,F_step (j+1),F_step j]
    ring

theorem U_29 (n : ℕ) : U (n+1)=29*U n-88*F n := by
  rw [U_fund (n+1),F_step,U_fund n]
  ring

theorem U_contrast (a m : ℕ) :
    U (a+1)*U (a+m)-U a*U (a+m+1)=88*F m := by
  induction a with
  | zero => simp only [zero_add,show U 0=1 from rfl,show U 1=29 from rfl,U_29 m];ring
  | succ a ih =>
    rw [show a+1+m=a+m+1 by omega,U_step a,show a+m+1+1=a+m+2 from rfl,U_step (a+m)]
    rw [← ih]
    ring

end Hex.Honey.Radial
