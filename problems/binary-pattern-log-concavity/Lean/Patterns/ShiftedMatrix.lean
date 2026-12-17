import Patterns.ShiftedOdd
import Patterns.OptimalBound
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

namespace Patterns.Shifted

open Finset

theorem M_pos (n r s : ℕ) : 0 < M n r s ↔ r+2*s ≤ 2*n := by
  rw [M, Finset.sum_pos_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    have hu := Finset.mem_range.mp hi
    have ht := (T_pos_iff r i).mp (Nat.pos_of_mul_pos_right h)
    have hc := Nat.choose_ne_zero_iff.mp (Nat.ne_of_gt (Nat.pos_of_mul_pos_left h))
    omega
  · intro h
    let i := (r+1)/2
    refine ⟨i, Finset.mem_range.mpr (by dsimp [i]; omega),
      Nat.mul_pos ((T_pos_iff _ _).mpr ?_) (Nat.choose_pos ?_)⟩ <;> dsimp [i] <;> omega

theorem M_zero (n s : ℕ) : M n 0 s = n.choose s := by
  rw [M, Finset.sum_range_succ']
  simp [T]

theorem M_one (n s : ℕ) : M (n+1) 1 s = n.choose s := by
  rw [M, Finset.sum_range_succ', Finset.sum_range_succ']
  have hz (i : ℕ) : T 1 (i+1+1) = 0 := by simp [T]
  simp [hz, show T 1 1 = 1 by decide, show T 1 0 = 0 by decide]

theorem M_succ (n r s : ℕ) :
    M (n+1) (r+2) s = M n r s + M n (r+1) s := by
  have h0 : T (r+2) 0 = 0 := by simp [T]
  rw [M, Finset.sum_range_succ']
  simp [h0, Cassini.T_recur, add_mul, Finset.sum_add_distrib, M]

private theorem choose₂ (j : ℕ) : (j+1).choose 2 * 2 = (j+1)*j := by
  simpa using Nat.choose_succ_right_eq (j+1) 1

private theorem choose₃ (j : ℕ) : (j+2).choose 3 * 6 = (j+2)*(j+1)*j := by
  have h : (j+2).choose 3 * 3 = (j+2).choose 2 * j := by
    simpa using Nat.choose_succ_right_eq (j+2) 2
  nlinarith only [h, congrArg (fun x : ℕ => x*j) (choose₂ (j+1))]

private theorem first_row (n s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ 2) (hn : s+2 ≤ n) :
    (s+1)*(M n 0 (s-1)*M n 2 (s+1)) < (s+s)*M n 1 s^2 := by
  rcases (show s=1 ∨ s=2 by omega) with rfl | rfl
  · obtain ⟨j,rfl⟩ : ∃ j, n=j+3 := ⟨n-3, by omega⟩
    rw [M_zero, M_succ _ 0, M_zero, M_one, M_one]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right, one_mul]
    nlinarith only [choose₂ j, choose₂ (j+1), Nat.zero_le j]
  · obtain ⟨j,rfl⟩ : ∃ j, n=j+4 := ⟨n-4, by omega⟩
    rw [M_zero, M_succ _ 0, M_zero, M_one, M_one]
    simp only [Nat.reduceSub, Nat.choose_one_right]
    have h₁ := choose₃ j
    have h₂ := choose₃ (j+1)
    have h₃ := Nat.pow_le_pow_left (le_of_eq (choose₂ (j+2)).symm) 2
    nlinarith only [h₃, congrArg (fun x : ℕ => (j+4)*x) h₁,
      congrArg (fun x : ℕ => (j+4)*x) h₂, Nat.zero_le j, Nat.zero_le (j^2),
      Nat.zero_le (j^3)]

private theorem left_minor (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    M n (r-1) (s-1) * M n r s ≤ M n (r-1) s * M n r (s-1) := by
  simpa only [show s-1+1=s by omega, show r-1+1=r by omega] using M_minor n (r-1) (s-1)

private theorem right_minor (n r s : ℕ) :
    M n r s * M n (r+1) (s+1) ≤ M n (r+1) s * M n r (s+1) := by
  simpa only [Nat.mul_comm] using M_minor n r s

private theorem odd_case (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hs' : s ≤ r+1) (ho : r%2=1) (hn : r+1 ≤ n) (hu : 0 < M n r s)
    (ht : r+1+2*(s+1) ≤ 2*n) :
    Nat.fib (r+1)^2*(s+1)*(M n (r-1) (s-1)*M n (r+1) (s+1)) <
      (Nat.fib (r+1)^2*s+s)*M n r s^2 := by
  by_cases h1 : r=1
  · subst r
    simpa [show Nat.fib 2 = 1 by decide] using first_row n s hs hs' (by omega)
  let h := (r+1)/2
  let e := n-h-s
  have hh : 2 ≤ h := by dsimp [h]; omega
  have hrel : 2*h=r+1 := by dsimp [h]; omega
  have hpos : 0 < e := by dsimp [e]; omega
  have hor := Cassini.odd_bound n h s (by omega) (by omega)
  rw [show 2*h-2=r-1 by omega, show 2*h-1=r by omega, hrel] at hor
  have hver := M_newton n r s (by omega) hs (by omega)
  have hrect := weighted_diagonal_product (e := e) hu (left_minor n r s hr hs)
    (right_minor n r s) hor hver
  have hl := odd_slack (n := n) (e := e) hh hs (by omega) (by dsimp [e]; omega) hpos
  rw [show 2*h-1=r by omega, hrel] at hl
  by_contra! hneg
  have hne := Nat.mul_le_mul_right (e+1) hneg
  have hR := Nat.mul_le_mul_left (Nat.fib (r+1)^2) hrect
  have hS := Nat.mul_le_mul_left s hl
  nlinarith only [hne, hR, hS, Nat.mul_pos hs (Nat.pow_pos (n := 2) hu)]

private theorem even_horizontal (n r s h : ℕ) (hr : r=2*h) (hh : 1 ≤ h) (hn : r+1 ≤ n) :
    Nat.fib (r+1)^2 * (M n (r-1) s * M n (r+1) s) + M n r s ^ 2 ≤
      Nat.fib (r+1)^2 * M n r s ^ 2 := by
  have hc := Cassini.even_square n h s hh (by omega)
  rw [← hr] at hc
  have hrow : ∑ i ∈ range (n+1), T r i = Nat.fib (r+1) := by
    rw [← sum_tilingRow]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    simp [T, show ¬ i ≤ r from (by simp only [Finset.mem_range] at hi; omega)]
  have hu : M n r s ≤ Nat.fib (r+1) * (n-h).choose s := by
    rw [M, ← hrow, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    by_cases hz : T r i = 0
    · simp [hz]
    have hi := (T_pos_iff _ _).mp (Nat.pos_of_ne_zero hz)
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose s (by omega))
  nlinarith only [Nat.mul_le_mul_left (Nat.fib (r+1)^2) hc, Nat.pow_le_pow_left hu 2]

private theorem even_case (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (he : r%2=0) (hn : r+1 ≤ n) (hu : 0 < M n r s)
    (ht : r+1+2*(s+1) ≤ 2*n) :
    Nat.fib (r+1)^2*(s+1)*(M n (r-1) (s-1)*M n (r+1) (s+1)) +
      s*M n r s^2 < Nat.fib (r+1)^2*s*M n r s^2 := by
  let F := Nat.fib (r+1)
  let u := M n r s
  let t := M n r (s-1) * M n r (s+1) * (s+1)
  have hF : 1 < F^2 := by
    have h : 2 ≤ F := Nat.fib_mono (show 3 ≤ r+1 by omega)
    exact lt_of_lt_of_le (by decide : 1 < 2^2) (Nat.pow_le_pow_left h 2)
  have hv : t < u^2*s := by
    have hw := M_newton n r s (by omega) hs (by omega)
    by_contra! hneg
    have hmul := Nat.mul_le_mul_right (n-(r+1)/2-s+1) hneg
    dsimp [t,u] at hmul
    nlinarith only [hmul, hw, Nat.mul_pos (Nat.pow_pos (n := 2) hu) hs]
  have hc := even_horizontal n r s (r/2) (by omega) (by omega) hn
  have hrect := Nat.mul_le_mul (left_minor n r s hr hs) (right_minor n r s)
  have hcmp : F^2*(s+1)*(M n (r-1) (s-1)*M n (r+1) (s+1)) + t ≤ F^2*t := by
    apply Nat.le_of_mul_le_mul_right (c := M n r s ^ 2) _ (Nat.pow_pos hu)
    dsimp [t,F]
    nlinarith only [Nat.mul_le_mul_right (Nat.fib (r+1)^2*(s+1)) hrect,
      Nat.mul_le_mul_right (M n r (s-1)*M n r (s+1)*(s+1)) hc]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hF.le
  have hzpos : 0 < z := by omega
  change F^2*(s+1)*(M n (r-1) (s-1)*M n (r+1) (s+1)) + s*u^2 < F^2*s*u^2
  rw [hz] at hcmp ⊢
  nlinarith only [hcmp, Nat.mul_lt_mul_of_pos_left hv hzpos]

/-- Strict Fibonacci bound along every relevant shifted diagonal of M.
The tiling length r need not equal s+2. -/
theorem matrix_gap (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hl : r ≤ s+2)
    (hi : s ≤ r+1) (hu : 0 < M n r s) :
    1+(s : ℝ)*(-1 : ℝ)^r/(Nat.fib (r+1) : ℝ)^2 <
      ((s : ℝ)+1)*(1-(M n (r-1) (s-1) : ℝ)*M n (r+1) (s+1)/(M n r s : ℝ)^2) := by
  have hb : 0 < (M n r s : ℝ) := by exact_mod_cast hu
  have hf : 0 < (Nat.fib (r+1) : ℝ) := by
    exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < r+1))
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  by_cases ht : r+1+2*(s+1) ≤ 2*n
  · have hn : r+1 ≤ n := by omega
    by_cases ho : r%2=1
    · have h := (Nat.odd_iff.mpr ho).neg_one_pow (α := ℝ)
      rw [h]
      have hv : (Nat.fib (r+1) : ℝ)^2*((s : ℝ)+1)*
          ((M n (r-1) (s-1) : ℝ)*M n (r+1) (s+1)) <
          ((Nat.fib (r+1) : ℝ)^2*s+s)*(M n r s : ℝ)^2 := by
        exact_mod_cast odd_case n r s hr hs hi ho hn hu ht
      field_simp [hb.ne', hf.ne']
      nlinarith only [hv]
    · have he : r%2=0 := by omega
      rw [(Nat.even_iff.mpr he).neg_one_pow]
      have hv : (Nat.fib (r+1) : ℝ)^2*((s : ℝ)+1)*
          ((M n (r-1) (s-1) : ℝ)*M n (r+1) (s+1)) +
          (s : ℝ)*(M n r s : ℝ)^2 < (Nat.fib (r+1) : ℝ)^2*s*(M n r s : ℝ)^2 := by
        exact_mod_cast even_case n r s hr hs he hn hu ht
      field_simp [hb.ne', hf.ne']
      nlinarith only [hv]
  · have hz : M n (r+1) (s+1) = 0 := by
      have := M_pos n (r+1) (s+1)
      omega
    rw [hz, Nat.cast_zero, mul_zero, zero_div, sub_zero, mul_one]
    by_cases ho : r%2=1
    · rw [(Nat.odd_iff.mpr ho).neg_one_pow]
      have hv : 0 < (s : ℝ)/(Nat.fib (r+1) : ℝ)^2 := by positivity
      rw [mul_neg_one, neg_div]
      linarith only [hv, hs']
    · have he : r%2=0 := by omega
      rw [(Nat.even_iff.mpr he).neg_one_pow, mul_one]
      have h2 : (2 : ℝ) ≤ Nat.fib (r+1) := by
        exact_mod_cast (show 2 ≤ Nat.fib (r+1) from Nat.fib_mono (show 3 ≤ r+1 by omega))
      have hd : (1 : ℝ) < (Nat.fib (r+1) : ℝ)^2 := by nlinarith only [h2]
      have hv := div_lt_self hs' hd
      linarith

end Patterns.Shifted
