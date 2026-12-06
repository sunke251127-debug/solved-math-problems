import Patterns.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section

namespace Patterns.Cassini

open Finset Polynomial

theorem T_pos {r m : ℕ} : 0 < T r m ↔ m ≤ r ∧ r ≤ 2*m := by
  by_cases hm : m ≤ r
  · simp only [T, hm, if_true, true_and]
    constructor
    · intro h
      by_contra! hn
      rw [Nat.choose_eq_zero_of_lt (show m < r - m by omega)] at h
      omega
    · intro h
      exact Nat.choose_pos (by omega)
  · simp [T, hm]

theorem T_recur (r m : ℕ) : T (r+2) (m+1) = T r m + T (r+1) m := by
  by_cases h : m ≤ r
  · have hm : m + 1 ≤ r + 2 := by omega
    have hm' : m ≤ r + 1 := by omega
    rw [T, if_pos hm, T, if_pos h, T, if_pos hm',
      show r+2-(m+1) = (r-m)+1 by omega, Nat.choose_succ_succ,
      show r+1-m = (r-m)+1 by omega]
  · by_cases h' : m = r+1
    · subst m
      simp [T]
    · simp [T, show ¬m+1≤r+2 by omega, show ¬m≤r+1 by omega, h]

def tilingPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => X
  | r+2 => X * (tilingPoly r + tilingPoly (r+1))

theorem coeff_tilingPoly (r m : ℕ) : (tilingPoly r).coeff m = T r m := by
  induction r using Nat.twoStepInduction generalizing m with
  | zero => cases m <;> simp [tilingPoly, T, coeff_one]
  | one =>
    cases m with
    | zero => simp [tilingPoly, T]
    | succ m => cases m <;> simp [tilingPoly, T, coeff_X]
  | more r h₀ h₁ =>
    cases m with
    | zero => simp [tilingPoly, T, Nat.choose_eq_zero_of_lt]
    | succ m =>
      rw [tilingPoly, coeff_X_mul, coeff_add, h₀, h₁, T_recur, Nat.cast_add]

theorem polynomial_cassini (r : ℕ) :
    tilingPoly (r+1)^2 - tilingPoly r * tilingPoly (r+2) = (-X)^(r+1) := by
  induction r with
  | zero => simp [tilingPoly]; ring
  | succ r ih =>
    rw [pow_succ (-X), ← ih]
    change tilingPoly (r+2)^2 - tilingPoly (r+1) * (X * (tilingPoly (r+1) + tilingPoly (r+2))) = _
    rw [show tilingPoly (r+2) = X * (tilingPoly r + tilingPoly (r+1)) from rfl]
    ring

def weighted (r : ℕ) (a : ℕ → ℚ) : Polynomial ℚ :=
  ∑ m ∈ range (r+1), monomial m ((T r m : ℚ)*a m)

theorem coeff_weighted (r m : ℕ) (a : ℕ → ℚ) :
    (weighted r a).coeff m = T r m * a m := by
  classical
  by_cases h : m ≤ r
  · simp [weighted, finset_sum_coeff, coeff_monomial, show m < r+1 by omega]
  · simp [weighted, finset_sum_coeff, coeff_monomial, show ¬ m < r+1 by omega, T, h]

theorem weighted_one (r : ℕ) : weighted r (fun _ => 1) = tilingPoly r := by
  ext m
  simp [coeff_weighted, coeff_tilingPoly]

theorem ratio_up {r m : ℕ} (hm : m ≤ r) (hr : r ≤ 2*m) :
    (T (r+1) m : ℚ) * ((r:ℚ)+1-m) = (T r m : ℚ)*(2*(m:ℚ)-r) := by
  have hh := Nat.choose_succ_right_eq m (r-m)
  have h' : m ≤ r+1 := by omega
  unfold T
  rw [if_pos h', if_pos hm, show r+1-m = r-m+1 by omega]
  have h₁ : ((r-m+1:ℕ):ℚ) = (r:ℚ)+1-m := by
    rw [Nat.cast_add, Nat.cast_sub hm]; push_cast; ring
  have h₂ : ((m-(r-m):ℕ):ℚ) = 2*(m:ℚ)-r := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hm]; ring
  rw [← h₁, ← h₂]
  exact_mod_cast hh

theorem ratio_down {r m : ℕ} (hp : 0 < r) (hm : m ≤ r) (hr : r ≤ 2*m) :
    (T (r-1) m : ℚ)*(2*(m:ℚ)-r+1) = (T r m : ℚ)*((r:ℚ)-m) := by
  by_cases he : m = r
  · subst m
    simp [T, show ¬r≤r-1 by omega]
  · have h := ratio_up (r := r-1) (m := m) (by omega) (by omega)
    rw [show r-1+1=r by omega, Nat.cast_sub (by omega : 1 ≤ r)] at h
    push_cast at h
    linarith

end Patterns.Cassini
