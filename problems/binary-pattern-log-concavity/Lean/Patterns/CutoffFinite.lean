import Patterns.OptimalBound
import Patterns.CutoffTilings

namespace Patterns

/-- The increase in each Fibonacci step starting at the fourth term is at least two. -/
private theorem fib_linear_lower (k : ℕ) (hk : 1 ≤ k) :
    2*k+1 ≤ Nat.fib (k+3) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction s with
  | zero => decide
  | succ s ih =>
    have h := Nat.fib_mono (show 3 ≤ s+3 by omega)
    change 2 ≤ Nat.fib (s+3) at h
    have hrec := Nat.fib_add_two (n := s+3)
    rw [show 1+s.succ+3 = (s+3)+2 by omega, hrec]
    rw [show 1+s+3 = s+3+1 by omega] at ih
    omega

private theorem second_weight_lower (h k : ℕ) (hh : 2 ≤ h) (hr : k+3 = 2*h) :
    3*k+1 ≤ 2*h+(h+1).choose 3 := by
  by_cases htwo : h = 2
  · subst h
    have : k = 1 := by omega
    subst k
    decide
  obtain ⟨g, hg⟩ : ∃ g, h = g+3 := ⟨h-3, by omega⟩
  have hB : ∀ s : ℕ, 4*s+4 ≤ (s+4).choose 3 := by
    intro s
    induction s with
    | zero => decide
    | succ s ih =>
      have hl := Nat.choose_le_choose 2 (show 4 ≤ s+4 by omega)
      change 6 ≤ (s+4).choose 2 at hl
      rw [show s.succ+4=(s+4)+1 by omega, Nat.choose_succ_succ' (s+4) 2]
      change 4*(s+1)+4 ≤ (s+4).choose 2+(s+4).choose 3
      omega
  have hB' := hB g
  rw [show h+1=g+4 by omega]
  omega

/-- In the first two length ranges the first two tiling terms already imply L² ≥ e+k. -/
private theorem two_terms_square {h k e : ℕ} (hh : 2 ≤ h) (hr : k+3=2*h)
    (hshort : e ≤ 3*(k*(h-1))) :
    (e+k)^3 ≤ (h*(e+k)+(h+1).choose 3*e)^2 := by
  let B := (h+1).choose 3
  change (e+k)^3 ≤ (h*(e+k)+B*e)^2
  obtain ⟨g, hg⟩ : ∃ g, h = g+2 := ⟨h-2, by omega⟩
  have hk : k = 2*g+1 := by omega
  by_cases hsmall : e ≤ k
  · have hlin : e+k ≤ h^2 := by
      rw [hk] at hsmall ⊢
      rw [hg]
      nlinarith only [hsmall, Nat.zero_le (g*g)]
    calc
      _ = (e+k)*(e+k)^2 := by ring
      _ ≤ h^2*(e+k)^2 := Nat.mul_le_mul_right _ hlin
      _ = (h*(e+k))^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  · have hlin : 4*(e+k) ≤ (3*k+1)^2 := by
      rw [hk, show h-1=g+1 by omega] at hshort
      rw [hk]
      nlinarith only [hshort, Nat.zero_le (g*g), Nat.zero_le g]
    have hB : 3*k+1 ≤ 2*h+B := second_weight_lower h k hh hr
    have hw : (3*k+1)*(e+k) ≤ 2*(h*(e+k)+B*e) := by
      have hmul := Nat.mul_le_mul_right (e+k) hB
      have hBe := Nat.mul_le_mul_left B (show k ≤ e by omega)
      nlinarith only [hmul, hBe]
    apply Nat.le_of_mul_le_mul_left (c := 4) _ (by decide)
    calc
      _ = (4*(e+k))*(e+k)^2 := by ring
      _ ≤ (3*k+1)^2*(e+k)^2 := Nat.mul_le_mul_right _ hlin
      _ = ((3*k+1)*(e+k))^2 := by ring
      _ ≤ (2*(h*(e+k)+B*e))^2 := Nat.pow_le_pow_left hw _
      _ = _ := by ring

/-- Clearing denominators in (1−A/e)² ≥ (e+k)/(e+F²) for e ≥ 3A. -/
private theorem large_factor {k e A F : ℕ} (hlarge : 3*A ≤ e)
    (hF : 6*A+3*k ≤ F^2) :
    e^2*(e+k) ≤ (e-A)^2*(e+F^2) := by
  have hslack : 2*A*(e+F^2)+k*e ≤ e*F^2 := by
    have h₁ := Nat.mul_le_mul_right e hF
    have h₂ := Nat.mul_le_mul_right (2*F^2) hlarge
    nlinarith only [h₁,h₂]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show A ≤ e by omega)
  rw [hd, Nat.add_sub_cancel_left]
  rw [hd] at hslack
  nlinarith only [Nat.mul_le_mul_left (A+d) hslack, Nat.zero_le (A^2*(A+d+F^2))]

/-- In the long-length range, square the union bound and absorb its error
using the growth of the tiling count. All comparisons are over the naturals. -/
private theorem large_weight_square {n h k e : ℕ} (hh : 2 ≤ h) (hk : 1 ≤ k)
    (hr : k+3=2*h) (hepos : 0 < e) (hlarge : 3*(k*(h-1)) ≤ e)
    (hlinear : Nat.fib (k+3) * ((n-h).choose k) * (e-k*(h-1)) ≤ M n (k+2) k * e) :
    Nat.fib (k+3)^2 * (e+k) * ((n-h).choose k)^2 ≤
       (M n (k+2) k)^2 * (e+Nat.fib (k+3)^2) := by
  let F := Nat.fib (k+3)
  let A := k*(h-1)
  let a := (n-h).choose k
  let u := M n (k+2) k
  change F*a*(e-A) ≤ u*e at hlinear
  change F^2*(e+k)*a^2 ≤ u^2*(e+F^2)
  have hF : 6*A+3*k ≤ F^2 := by
    have hmin : 2*k+1 ≤ F := fib_linear_lower k hk
    obtain ⟨g, hg⟩ : ∃ g, h=g+2 := ⟨h-2, by omega⟩
    have hpoly : 6*A+3*k ≤ (2*k+1)^2 := by
      dsimp [A]
      rw [show h-1=g+1 by omega, show k=2*g+1 by omega]
      nlinarith only [Nat.zero_le (g*g)]
    exact hpoly.trans (Nat.pow_le_pow_left hmin 2)
  have hfactor := large_factor (k := k) (F := F) hlarge hF
  apply Nat.le_of_mul_le_mul_right (c := e^2) _ (Nat.pow_pos hepos)
  calc
    _ = (F*a)^2*(e^2*(e+k)) := by ring
    _ ≤ (F*a)^2*((e-A)^2*(e+F^2)) := Nat.mul_le_mul_left _ hfactor
    _ = (F*a*(e-A))^2*(e+F^2) := by ring
    _ ≤ (u*e)^2*(e+F^2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlinear 2)
    _ = _ := by ring

private theorem cutoff_odd_slack {n h k e : ℕ} (hh : 2 ≤ h) (hk : 1 ≤ k)
    (hr : k+3=2*h) (he : e+k+h=n) (hepos : 0 < e) :
    Nat.fib (k+3)^2*e*((n-(h-1)).choose k*(n-h).choose k) ≤
      (M n (k+2) k)^2*(e+Nat.fib (k+3)^2) := by
  let F := Nat.fib (k+3)
  let a := (n-h).choose k
  let b := (n-(h-1)).choose k
  let u := M n (k+2) k
  change F^2*e*(b*a) ≤ u^2*(e+F^2)
  by_cases hshort : e ≤ 3*(k*(h-1))
  · have hterms := two_terms_square hh hr hshort
    have hp : F^2*k*(e+k)^3 ≤ (h*(e+k)+(h+1).choose 3*e)^2*(k*(e+F^2)) := by
      calc
        _ = (e+k)^3*(k*F^2) := by ring
        _ ≤ _ := Nat.mul_le_mul hterms (Nat.mul_le_mul_left k (Nat.le_add_left _ _))
    have hs := odd_weight_bound (n := n) hh hk hr he hepos hp
    apply Nat.le_of_mul_le_mul_left (c := k) _ hk
    change F^2*k*e*(b*a) ≤ u^2*(k*(e+F^2)) at hs
    nlinarith only [hs]
  · have hl : 3*(k*(h-1)) ≤ e := by omega
    have hlinear := cutoff_large_tiling_lower hh hk hr he hl
    have hs := large_weight_square hh hk hr hepos hl hlinear
    have hb : b*(e+1) = a*(e+k+1) := by
      have h₁ : n-(h-1)=n-h+1 := by omega
      have h₂ : n-h+1-k=e+1 := by omega
      have h₃ : n-h+1=e+k+1 := by omega
      simpa only [a,b,h₁,h₂,← h₃] using (Nat.choose_mul_succ_eq (n-h) k).symm
    have hedge : b*e ≤ a*(e+k) := by
      apply Nat.le_of_mul_le_mul_right (c := e+1) _ (by omega)
      calc
        _ = (b*(e+1))*e := by ring
        _ = (a*(e+k+1))*e := by rw [hb]
        _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left a (show e≤e+k by omega)]
    calc
      _ = (F^2*a)*(b*e) := by ring
      _ ≤ (F^2*a)*(a*(e+k)) := Nat.mul_le_mul_left _ hedge
      _ = F^2*(e+k)*a^2 := by ring
      _ ≤ _ := hs

private theorem diagonal_odd_fibonacci {n k : ℕ} (hk : 1 ≤ k) (ho : k%2=1)
    (htop : 3*(k+1)+2 ≤ 2*n) :
    Nat.fib (k+3)^2*(k+1)*(M n (k+1) (k-1)*M n (k+3) (k+1)) <
      (Nat.fib (k+3)^2*k+k)*(M n (k+2) k)^2 := by
  let h := (k+3)/2
  let e := n-h-k
  have hh : 2 ≤ h := by dsimp [h]; omega
  have hr : k+3=2*h := by dsimp [h]; omega
  have he : e+k+h=n := by dsimp [e,h]; omega
  have hepos : 0 < e := by dsimp [e,h]; omega
  have hu : 0 < M n (k+2) k := (diagonal_pos_iff n k).2 (by omega)
  have ha : M n (k+1) (k-1)*M n (k+2) k ≤ M n (k+1) k*M n (k+2) (k-1) := by
    simpa only [show k-1+1=k by omega] using M_minor n (k+1) (k-1)
  have hb : M n (k+2) k*M n (k+3) (k+1) ≤ M n (k+3) k*M n (k+2) (k+1) := by
    simpa only [Nat.mul_comm] using M_minor n (k+2) k
  have hhor := Cassini.odd_bound n h k (by omega) (by omega)
  rw [← show k+2=2*h-1 by omega, ← hr, show k+3-2=k+1 by omega] at hhor
  have hver := M_newton n (k+2) k (by omega) hk (by omega)
  have hrect := weighted_diagonal_product (e := e) hu ha hb hhor hver
  have hs := cutoff_odd_slack hh hk hr he hepos
  by_contra! hneg
  have hne := Nat.mul_le_mul_right (e+1) hneg
  have hR := Nat.mul_le_mul_left (Nat.fib (k+3)^2) hrect
  have hS := Nat.mul_le_mul_left k hs
  nlinarith only [hne, hR, hS, Nat.mul_pos hk (Nat.pow_pos (n := 2) hu)]

/-- On an odd column every finite normalized gap strictly exceeds the
fixed-column limit. Both sides have been multiplied by the positive
Fibonacci denominator and the square of the center coefficient. -/
theorem wordCount_odd_fibonacci_bound (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hi : k ≤ (2*n-2)/3) (ho : k%2=1) :
    Nat.fib (k+3)^2*(k+1)*(wordCount n (k-1)*wordCount n (k+1)) <
      (Nat.fib (k+3)^2*k+k)*wordCount n k^2 := by
  rw [wordCount_eq_M n (k-1) hn, wordCount_eq_M n (k+1) hn, wordCount_eq_M n k hn,
      show k-1+2=k+1 by omega]
  by_cases hint : 3*(k+1)+2 ≤ 2*n
  · exact diagonal_odd_fibonacci hk ho hint
  · have hz : M n (k+1+2) (k+1) = 0 := by
      have := diagonal_pos_iff n (k+1)
      omega
    rw [hz, Nat.mul_zero, Nat.mul_zero]
    exact Nat.mul_pos (by omega) (Nat.pow_pos ((diagonal_pos_iff n k).2 (by omega)))

end Patterns
