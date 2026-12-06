import Ascent.Automaton
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Ascent

theorem risesFrom_le_length (x : Nat) (w : List Nat) : risesFrom x w ≤ w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons y w ih =>
    have h := ih y
    simp only [risesFrom,List.length_cons]
    split <;> omega

theorem cap_le_length (w : List Nat) : cap w ≤ w.length := by
  cases w with
  | nil => decide
  | cons x w => simpa [cap,ascents] using Nat.add_le_add_right (risesFrom_le_length x w) 1

theorem A_le_factorial (n : Nat) : A n ≤ n.factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := sum_words_succ n (fun _ => 1)
    simp at h
    calc
      A (n+1) = ∑ p ∈ words n, (choices p).card := h
      _ ≤ ∑ _p ∈ words n, (n+1) := by
        apply Finset.sum_le_sum
        intro p hp
        have hh := Finset.card_le_card (Finset.sdiff_subset (s := Finset.range (cap p+1))
          (t := blocked p))
        have hl := (mem_words_iff.mp hp).1
        simp only [Finset.card_range] at hh
        exact hh.trans (by have := cap_le_length p; omega)
      _ = A n * (n+1) := by simp [A]
      _ ≤ _ := by simpa [Nat.factorial_succ,Nat.mul_comm] using Nat.mul_le_mul_right (n+1) ih

end Ascent
