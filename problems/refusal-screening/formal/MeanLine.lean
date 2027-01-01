import TreePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A supporting line for the cost weighted by the number of addresses.
   n is the log of the reference cell size M; H is M divided by the cap L
   on the number of positive states of a sensitive question. -/
namespace Screening.TreeMean
open Screening.TreeTests

theorem expansion {s d : ℕ} (sd : 1 ≤ s) (pd : 1 ≤ d) :
    (d+s)*(2*d+s+1) ≤ 2^(s+1)*d*(d+1) := by
  induction s,sd using Nat.le_induction with
  | base =>
    have a := Nat.mul_le_mul_right (d+1) pd
    norm_num
    linarith only [a]
  | succ s h ih =>
    rw [Nat.pow_succ]
    have a := Nat.mul_le_mul_left (d+s) (show 4 ≤ 2*d+s+1 by omega)
    have b := Nat.mul_le_mul_right (2*d+s+1) (show 2 ≤ d+s by omega)
    linarith only [a,b,ih,h,pd]

theorem budget_product {s t d : ℕ} (ps : 1 ≤ s) (st : s ≤ t) (pd : 1 ≤ d) :
    ((t+s)*2^s+(d+t))*(2*d+t+1) ≤ 2^(s+1)*(d+t)*(d+t+1) := by
  have g := expansion ps pd
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le st
  have f : 2 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0<2) ps
  have e := Nat.mul_le_mul_right (2*d+(s+v)+1) (Nat.mul_le_mul_right v f)
  have h := Nat.mul_le_mul_right v (show d+s ≤ 2*d+(s+v)+1 by omega)
  rw [Nat.pow_succ] at g ⊢
  linarith only [g,e,h]

theorem below_line {t D L H : ℕ} (b : D ≤ t*L) :
    D*(2*H+1) ≤ D*t+(H*L)*(H+1) := by
  by_cases p : 2*H+1 ≤ t
  · exact (Nat.mul_le_mul_left D p).trans (Nat.le_add_right _ _)
  have h : t*(2*H+1) ≤ t*t+H*(H+1) := by
    rcases le_or_gt t H with h|h
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
      linarith only [Nat.zero_le v,Nat.zero_le (v*v)]
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show H+1 ≤ t from h)
    linarith only [Nat.zero_le v,Nat.zero_le (v*v)]
  obtain ⟨x,r⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge p)
  have a := Nat.mul_le_mul_right L h
  rw [r] at a ⊢
  linarith only [a,Nat.mul_le_mul_right x b]

end Screening.TreeMean
