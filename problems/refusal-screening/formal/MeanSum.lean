import MeanSupport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Screening.TreeMean
open Screening.TreeTests Finset

theorem uniform_line {C N n : ℕ} (h : C ≤ 2^N) :
    C*(n+2) ≤ C*N + 2*2^n := by
  by_cases p : n+2 ≤ N
  · exact (Nat.mul_le_mul_left C p).trans (Nat.le_add_right _ _)
  obtain ⟨d,g⟩ := Nat.exists_eq_add_of_le (show N ≤ n+1 by omega)
  have a : 1+d ≤ 2^d := by simpa using pay_delta 1 d (by decide)
  have v := Nat.mul_le_mul h a
  rw [← Nat.pow_add,← g,Nat.pow_succ] at v
  linarith only [congrArg (C * ·) g, v]

variable {P : Type} [Fintype P] {n H : ℕ} {C D N : P → ℕ}

theorem sum_line {f : P → ℕ} {a b : ℕ}
    (h : ∀ p, C p*a ≤ C p*N p+f p)
    (u : ∑ p, f p ≤ (∑ p, C p)*b) :
    (∑ p, C p)*a ≤ (∑ p, C p*N p)+(∑ p, C p)*b := by
  have g := sum_le_sum (s:=univ) (fun p _ => h p)
  rw [sum_add_distrib,← sum_mul] at g
  exact g.trans (Nat.add_le_add_left u _)

theorem mean_information (size : ∑ p, C p = Fintype.card P*(2*2^n))
    (info : ∀ p, C p ≤ 2^N p) :
    (∑ p, C p)*(n+1) ≤ ∑ p, C p*N p := by
  have u : (∑ _p : P, 2*2^n) ≤ (∑ p, C p)*1 := by simp [size]
  have g := sum_line (fun p => uniform_line (n:=n) (info p)) u
  linarith only [g]

theorem mean_pure (size : ∑ p, C p = Fintype.card P*(2*2^n))
    (clean : ∀ p, C p=2*D p)
    (line : ∀ p, D p*(n+2*H+1) ≤ D p*N p+2^n*(H+1)) :
    (∑ p, C p)*(n+H) ≤ ∑ p, C p*N p := by
  have u : (∑ _p : P, 2*2^n*(H+1)) ≤ (∑ p, C p)*(H+1) := by
    simp [size,Nat.mul_assoc]
  have g := sum_line (C:=C) (N:=N) (a:=n+2*H+1) (by
    intro p
    rw [clean]
    linarith only [line p]) u
  linarith only [g]

end Screening.TreeMean
