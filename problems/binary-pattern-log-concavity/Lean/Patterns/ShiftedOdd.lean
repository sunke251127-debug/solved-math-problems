import Patterns.CutoffTilings
import Patterns.Matrix
import Mathlib.Tactic.Positivity

/-! The lower estimate on odd tiling rows with binomial degree s at most
2h, independent of which diagonal the word model uses. -/

namespace Patterns.Shifted
open Finset

private theorem numeric_lower (h : ℕ) (hh : 3 ≤ h) :
    2*(h-1) ≤ (h+1).choose 3 ∧ 4*(h-1) ≤ Nat.fib (2*h) := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have hc := Nat.choose_le_choose 2 (show 4 ≤ h+1 by omega)
    change 6 ≤ (h+1).choose 2 at hc
    have hf := Nat.fib_mono (show 5 ≤ 2*h+1 by omega)
    change 5 ≤ Nat.fib (2*h+1) at hf
    rw [Nat.choose_succ_succ' (h+1) 2, show 2*(h+1)=2*h+2 by omega, Nat.fib_add_two]
    simp only [Nat.reduceAdd]
    omega

private theorem short_square (h s e : ℕ) (hh : 3 ≤ h) (hs : s ≤ 2*h)
    (he : e+s ≤ 3*(s*(h-1))) :
    (e+s)^3 ≤ (h*(e+s)+(h+1).choose 3*e)^2 := by
  let B := (h+1).choose 3
  let A := s*(h-1)
  let t := e+s
  have hB : 2*(h-1) ≤ B := (numeric_lower h hh).1
  have hA : 2*s ≤ A := by
    dsimp [A]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left s (show 2 ≤ h-1 by omega)
  have hB₁ : A ≤ h*B := by
    have h1 := Nat.mul_le_mul_right (h-1) hs
    have h2 := Nat.mul_le_mul_left h hB
    dsimp [A]
    nlinarith only [h1,h2]
  have hB₂ : 4*A ≤ 3*B^2 := by
    have h1 := Nat.mul_le_mul_right (h-1) hs
    have h2 := Nat.pow_le_pow_left hB 2
    have h3 := Nat.mul_le_mul_right (h-1) (show 2*h ≤ 3*(h-1) by omega)
    dsimp [A]
    nlinarith only [h1,h2,h3]
  have ht : t ≤ 3*A := he
  have hv : t^2 ≤ 2*h*B*t+B^2*e := by
    by_cases hsmall : t ≤ 2*A
    · have h' : t ≤ 2*h*B := by nlinarith only [hsmall, hB₁]
      nlinarith only [Nat.mul_le_mul_right t h', Nat.zero_le (B^2*e)]
    · have he' : 3*t ≤ 4*e := by dsimp [t] at *; omega
      have hb : A*t ≤ B^2*e := by
        nlinarith only [Nat.mul_le_mul_right t hB₂, Nat.mul_le_mul_left (B^2) he']
      have h' : t ≤ 2*h*B+A := by nlinarith only [ht, hB₁]
      nlinarith only [Nat.mul_le_mul_right t h', hb]
  have hl : s ≤ h^2 := by nlinarith only [hs, Nat.mul_le_mul_left h hh, Nat.zero_le h]
  change t^3 ≤ (h*t+B*e)^2
  have ht' : t ≤ h^2+e := by dsimp [t]; omega
  nlinarith only [Nat.mul_le_mul_right (t^2) ht', Nat.mul_le_mul_right e hv]

private theorem small_row (s e : ℕ) (hs : s ≤ 4) :
    3^2*(e+s)^3 ≤ (2*(e+s)+e)^2*(e+3^2) := by
  have h₁ : 15*s ≤ 81 := by omega
  have h₂ : 23*s ≤ 108 := by omega
  nlinarith only [Nat.mul_le_mul_right (e^2) h₁, Nat.mul_le_mul_right (s*e) h₂,
    Nat.mul_le_mul_right (9*s^2) hs]

private theorem long_square {e s A F : ℕ} (he : 3*A ≤ e+s)
    (hf : 2*s+9*A ≤ 2*F^2) :
    (e+s)^3 ≤ (e+s-A)^2*(e+F^2) := by
  let t := e+s
  have h : t-A+A=t := Nat.sub_add_cancel (by dsimp [t]; omega)
  have h₁ : t^2 ≤ (t-A)^2 + 2*A*t := by
    nlinarith only [congrArg (fun x : ℕ => x^2) h, Nat.zero_le (A^2),
      congrArg (fun x : ℕ => A*x) h]
  have h₂ : 4*t^2 ≤ 9*(t-A)^2 := by
    have h' : 2*t ≤ 3*(t-A) := by dsimp [t]; omega
    nlinarith only [Nat.pow_le_pow_left h' 2]
  have h₃ : 2*t+9*A ≤ 2*(e+F^2) := by dsimp [t]; omega
  change t^3 ≤ (t-A)^2*(e+F^2)
  nlinarith only [Nat.mul_le_mul_right t h₁, Nat.mul_le_mul_left A h₂,
    Nat.mul_le_mul_left ((t-A)^2) h₃]

private theorem fib_lower (h s : ℕ) (hh : 3 ≤ h) (hs : s ≤ 2*h) :
    2*s+9*(s*(h-1)) ≤ 2*Nat.fib (2*h)^2 := by
  have hf := (numeric_lower h hh).2
  have h1 : 2*h ≤ 3*(h-1) := by omega
  have h2 : 2*s ≤ 3*(h-1)^2 := by
    nlinarith only [show s ≤ 3*(h-1) by omega,
      Nat.mul_le_mul_right (h-1) (show 2 ≤ h-1 by omega)]
  nlinarith only [Nat.pow_le_pow_left hf 2, h2, Nat.mul_le_mul_right (h-1) hs,
    Nat.mul_le_mul_right (h-1) h1, Nat.zero_le ((h-1)^2)]

private theorem two_terms {n h s e : ℕ} (hh : 2 ≤ h) (hs : 1 ≤ s)
    (he : n=e+s+h) (hp : 0 < e) :
    (n-h).choose s * (h*(e+s)+(h+1).choose 3*e) ≤ M n (2*h-1) s * (e+s) := by
  let a := (n-h).choose s
  let b := (n-(h+1)).choose s
  let B := (h+1).choose 3
  have hb : b*(e+s)=a*e := by
    have h₁ : n-(h+1)+1=n-h := by omega
    have h₂ : n-h=e+s := by omega
    simpa only [a,b,h₁,h₂,show e+s-s=e by omega] using Nat.choose_mul_succ_eq (n-(h+1)) s
  have hterms : h*a+B*b ≤ M n (2*h-1) s := by
    let f := fun i => T (2*h-1) i * (n-i).choose s
    have hsub : ({h,h+1} : Finset ℕ) ⊆ range (n+1) := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rw [mem_range]
      omega
    have ht : T (2*h-1) h = h := by
      simp only [T, if_pos (show h≤2*h-1 by omega), show 2*h-1-h=h-1 by omega]
      rw [Nat.choose_symm (k := 1) (n := h) (by omega : 1≤h), Nat.choose_one_right]
    have ht' : T (2*h-1) (h+1) = B := by
      simp only [T, if_pos (show h+1≤2*h-1 by omega), show 2*h-1-(h+1)=h+1-3 by omega]
      exact Nat.choose_symm (by omega : 3≤h+1)
    simpa only [Finset.sum_pair (by omega : h ≠ h+1), f, ht, ht', a, b, M] using
      (Finset.sum_le_sum_of_subset (f := f) hsub)
  change a * (h*(e+s)+B*e) ≤ _
  calc
    _ = h*a*(e+s)+B*(a*e) := by ring
    _ = (h*a+B*b)*(e+s) := by rw [← hb]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hterms

/-- Apply the union bound with the full sample space t=e+s, without
replacing the denominator by the smaller slack e. -/
private theorem union_bound {n h s e : ℕ} (hh : 2 ≤ h) (hs : 1 ≤ s)
    (he : n=e+s+h) (hl : 3*(s*(h-1)) ≤ e+s) :
    (n-h).choose s * (Nat.fib (2*h)*(e+s-s*(h-1))) ≤ M n (2*h-1) s * (e+s) := by
  let t := e+s
  let A := s*(h-1)
  let q := (t-1).choose (s-1)
  have ht : n-h=t := by dsimp [t]; omega
  have hA : A ≤ t := by dsimp [A,t]; omega
  have hq : t*q = t.choose s * s := by
    have hq' := Nat.add_one_mul_choose_eq (t-1) (s-1)
    rw [show t-1+1=t by dsimp [t]; omega, show s-1+1=s by omega] at hq'
    exact hq'
  have hterm (i : ℕ) : T (2*h-1) i * (t.choose s*(t-A)) ≤
      T (2*h-1) i * ((n-i).choose s*t) := by
    by_cases hz : T (2*h-1) i = 0
    · simp [hz]
    apply Nat.mul_le_mul_left
    have hpos := (T_pos_iff _ _).mp (Nat.pos_of_ne_zero hz)
    have hi : i-h ≤ h-1 := by omega
    have hi' : i-h ≤ t := hi.trans ((Nat.le_mul_of_pos_left _ hs).trans hA)
    have hu := choose_avoid_union t s (i-h) hs hi'
    rw [show t-(i-h)=n-i by omega] at hu
    have hmul : t.choose s * t ≤ (n-i).choose s*t + t.choose s*A := by
      calc
        _ ≤ ((n-i).choose s + (i-h)*q)*t := Nat.mul_le_mul_right _ hu
        _ = (n-i).choose s*t + (i-h)*(t*q) := by ring
        _ = (n-i).choose s*t + t.choose s*(s*(i-h)) := by rw [hq]; ring
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left s hi)) _
    have heq : t.choose s * (t-A) + t.choose s*A = t.choose s*t := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hA]
    omega
  have hsub : range (2*h-1+1) ⊆ range (n+1) := by
    have hmin : h-1 ≤ t := (Nat.le_mul_of_pos_left _ hs).trans hA
    exact range_subset_range.mpr (by omega)
  rw [ht]
  calc
    _ = ∑ i ∈ range (2*h-1+1), T (2*h-1) i * (t.choose s*(t-A)) := by
      rw [← sum_mul, sum_tilingRow, show 2*h-1+1=2*h by omega]
      dsimp [t,A]
      ring
    _ ≤ ∑ i ∈ range (2*h-1+1), T (2*h-1) i * ((n-i).choose s*t) :=
      sum_le_sum fun i _ => hterm i
    _ ≤ ∑ i ∈ range (n+1), T (2*h-1) i * ((n-i).choose s*t) := sum_le_sum_of_subset hsub
    _ = _ := by simp only [M, t, sum_mul, Nat.mul_assoc]

private theorem combine {F t e a u v : ℕ} (ht : 0 < t)
    (h₁ : a*v ≤ u*t) (h₂ : F^2*t^3 ≤ v^2*(e+F^2)) :
    F^2*t*a^2 ≤ u^2*(e+F^2) := by
  apply Nat.le_of_mul_le_mul_right (c := t^2) _ (Nat.pow_pos ht)
  calc
    _ = a^2*(F^2*t^3) := by ring
    _ ≤ a^2*(v^2*(e+F^2)) := Nat.mul_le_mul_left _ h₂
    _ = (a*v)^2*(e+F^2) := by ring
    _ ≤ (u*t)^2*(e+F^2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ 2)
    _ = _ := by ring

/-- A uniform slack estimate for all four degree shifts, including the
two lowest nontrivial tiling terms and the full long-row estimate. -/
theorem odd_slack {n h s e : ℕ} (hh : 2 ≤ h) (hs : 1 ≤ s) (hk : s ≤ 2*h)
    (he : n=e+s+h) (hp : 0 < e) :
    Nat.fib (2*h)^2*e*((n-(h-1)).choose s*(n-h).choose s) ≤
      M n (2*h-1) s ^ 2 * (e+Nat.fib (2*h)^2) := by
  let F := Nat.fib (2*h)
  let a := (n-h).choose s
  let b := (n-(h-1)).choose s
  have ht : 0 < e+s := by omega
  have hv : F^2*(e+s)*a^2 ≤ M n (2*h-1) s ^ 2 * (e+F^2) := by
    have h12 := two_terms hh hs he hp
    by_cases h2 : h = 2
    · subst h
      apply combine ht h12
      change 3^2*(e+s)^3 ≤ (2*(e+s)+1*e)^2*(e+3^2)
      rw [one_mul]
      exact small_row s e hk
    have hh3 : 3 ≤ h := by omega
    by_cases hshort : e+s ≤ 3*(s*(h-1))
    · apply combine ht h12
      rw [Nat.mul_comm (F^2)]
      exact Nat.mul_le_mul (short_square h s e hh3 hk hshort) (Nat.le_add_left _ _)
    · have hl : 3*(s*(h-1)) ≤ e+s := by omega
      apply combine ht (union_bound hh hs he hl)
      rw [Nat.mul_pow, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (long_square hl (fib_lower h s hh3 hk))
  have hb : b*(e+1) = a*(e+s+1) := by
    have h₁ : n-(h-1)=n-h+1 := by omega
    have h₂ : n-h+1-s=e+1 := by omega
    have h₃ : n-h+1=e+s+1 := by omega
    simpa only [a,b,h₁,h₂,← h₃] using (Nat.choose_mul_succ_eq (n-h) s).symm
  have hedge : b*e ≤ a*(e+s) := by
    apply Nat.le_of_mul_le_mul_right (c := e+1) _ (by omega)
    calc
      _ = (b*(e+1))*e := by ring
      _ = (a*(e+s+1))*e := by rw [hb]
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left a (show e ≤ e+s by omega)]
  change F^2*e*(b*a) ≤ _
  calc
    _ = (F^2*a)*(b*e) := by ring
    _ ≤ (F^2*a)*(a*(e+s)) := Nat.mul_le_mul_left _ hedge
    _ = F^2*(e+s)*a^2 := by ring
    _ ≤ _ := hv

end Patterns.Shifted
