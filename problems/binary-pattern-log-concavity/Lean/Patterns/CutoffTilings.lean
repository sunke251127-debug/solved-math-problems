import Patterns.CassiniPoly
import Mathlib.Data.Nat.Fib.Basic

namespace Patterns

open Finset

/-- Total weight of length-`r` tilings. Mathlib's antidiagonal identity
is proved by Pascal's recurrence and the Fibonacci recurrence. -/
theorem sum_tilingRow (r : ℕ) :
    ∑ m ∈ range (r+1), T r m = Nat.fib (r+1) := by
  rw [Nat.fib_succ_eq_sum_choose, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  apply sum_congr rfl
  intro m hm
  simp [T, show m ≤ r by simpa using mem_range.mp hm]

/-- The nonzero terms of the row of board length `2*h-1` sum to `F_(2*h)`. -/
theorem sum_odd_tiling_weights (h : ℕ) (hh : 1 ≤ h) :
    ∑ i ∈ range h, (h+i).choose (h-1-i) = Nat.fib (2*h) := by
  have hsum := sum_tilingRow (2*h-1)
  rw [show 2*h-1+1=h+h by omega, sum_range_add] at hsum
  have hzero : ∑ m ∈ range h, T (2*h-1) m = 0 := by
    apply sum_eq_zero
    intro m hm
    have hm' := mem_range.mp hm
    have hp := Cassini.T_pos (r := 2*h-1) (m := m)
    omega
  rw [hzero, zero_add, ← two_mul] at hsum
  rw [← hsum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  simp only [T, if_pos (show h+i≤2*h-1 by omega), show 2*h-1-(h+i)=h-1-i by omega]

/-- Pascal's rule bounds the number of `k`-subsets meeting any of `i`
designated positions by the sum of their individual incidence counts. -/
theorem choose_avoid_union (N k i : ℕ) (hk : 0 < k) (hi : i ≤ N) :
    N.choose k ≤ (N-i).choose k + i * (N-1).choose (k-1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hprev := ih (by omega)
    have hs : N-i = (N-(i+1))+1 := by omega
    have hpas : (N-i).choose k = (N-(i+1)).choose (k-1) + (N-(i+1)).choose k := by
      rw [hs, Nat.choose_succ_left _ _ hk]
    have hinc := Nat.choose_le_choose (k-1) (show N-(i+1) ≤ N-1 by omega)
    rw [hpas] at hprev
    rw [Nat.succ_mul]
    omega

/-- The third parameter range of the odd-column proof, before squaring.
The factors `e` and `(n-h).choose k` clear the normalization of the weights. -/
theorem cutoff_large_tiling_lower {n h k e : ℕ} (hh : 2 ≤ h) (hk : 0 < k)
    (hr : k+3=2*h) (he : e+k+h=n) (hl : 3*(k*(h-1)) ≤ e) :
    Nat.fib (k+3) * ((n-h).choose k) * (e-k*(h-1)) ≤ M n (k+2) k * e := by
  let a := (n-h).choose k
  let q := (e+k-1).choose (k-1)
  let A := k*(h-1)
  have hA : A ≤ e := by dsimp [A]; omega
  have hN : n-h=e+k := by omega
  have hq : e*q ≤ a*k := by
    calc
      _ ≤ ((e+k-1)+1)*q := Nat.mul_le_mul_right _ (by omega)
      _ = ((e+k-1)+1).choose ((k-1)+1)*((k-1)+1) :=
        Nat.add_one_mul_choose_eq _ _
      _ = _ := by simp only [a, hN, show e+k-1+1=e+k by omega, show k-1+1=k by omega]
  have hterm (m : ℕ) : T (k+2) m * (a*(e-A)) ≤ T (k+2) m * ((n-m).choose k * e) := by
    by_cases hz : T (k+2) m = 0
    · simp [hz]
    apply Nat.mul_le_mul_left
    obtain ⟨hm₁, hm₂⟩ := Cassini.T_pos.mp (Nat.pos_of_ne_zero hz)
    have hi : m-h ≤ h-1 := by omega
    have hAk : (m-h)*k ≤ A := by simpa [A, Nat.mul_comm] using Nat.mul_le_mul_left k hi
    have hk1 : 1 ≤ k := hk
    have hAe : h-1 ≤ A := by
      simpa [A] using Nat.mul_le_mul_right (h-1) hk1
    have hu := choose_avoid_union (e+k) k (m-h) hk (by omega)
    rw [show e+k-(m-h)=n-m by omega] at hu
    change (e+k).choose k ≤ (n-m).choose k + (m-h)*q at hu
    have hc : a*e ≤ (n-m).choose k*e + a*A := by
      calc
        _ ≤ ((n-m).choose k + (m-h)*q)*e := Nat.mul_le_mul_right e (by simpa [a,hN] using hu)
        _ = (n-m).choose k*e + (m-h)*(e*q) := by ring
        _ ≤ (n-m).choose k*e + (m-h)*(a*k) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _
        _ = (n-m).choose k*e + a*((m-h)*k) := by ring
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hAk) _
    have hz' : a*(e-A)+a*A=a*e := by rw [← Nat.mul_add, Nat.sub_add_cancel hA]
    omega
  have hsub : range (k+3) ⊆ range (n+1) := by
    exact range_subset_range.mpr (by omega)
  change Nat.fib (k+3)*a*(e-A) ≤ M n (k+2) k*e
  calc
    _ = ∑ m ∈ range (k+3), T (k+2) m * (a*(e-A)) := by
      rw [← sum_mul, sum_tilingRow]; ring
    _ ≤ ∑ m ∈ range (k+3), T (k+2) m * ((n-m).choose k*e) := sum_le_sum fun m _ => hterm m
    _ ≤ ∑ m ∈ range (n+1), T (k+2) m * ((n-m).choose k*e) := sum_le_sum_of_subset hsub
    _ = _ := by simp only [M, sum_mul, Nat.mul_assoc]

end Patterns
