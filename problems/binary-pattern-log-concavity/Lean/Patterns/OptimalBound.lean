import Patterns.Words
import Patterns.Matrix
import Patterns.Newton
import Patterns.Cassini
import Patterns.ThirdColumn

namespace Patterns

private theorem weighted_diagonal_product {x l u a b v w t k e : ℕ}
    (hu : 0 < u) (ha : l*u ≤ a*v) (hb : u*x ≤ b*w)
    (hhor : a*b ≤ u^2+t) (hver : v*w*(k+1)*(e+1) ≤ u^2*k*e) :
    l*x*(k+1)*(e+1) ≤ (u^2+t)*k*e := by
  have hrect := Nat.mul_le_mul ha hb
  have hbound := Nat.mul_le_mul hhor hver
  apply Nat.le_of_mul_le_mul_right (c := u^2) _ (Nat.pow_pos hu)
  calc
    _ ≤ (a*b)*(v*w*(k+1)*(e+1)) := by
      have := Nat.mul_le_mul_right ((k+1)*(e+1)) hrect
      nlinarith only [this]
    _ ≤ _ := by nlinarith only [hbound]

private theorem optimal_combine {x l u a b v w t k e : ℕ}
    (hu : 0 < u) (ha : l*u ≤ a*v) (hb : u*x ≤ b*w)
    (hhor : a*b ≤ u^2+t) (hver : v*w*(k+1)*(e+1) ≤ u^2*k*e)
    (ht : 9*k*e*t ≤ u^2*(e+9*k)) :
    9*(k+1)*(l*x) < (9*k+1)*u^2 := by
  have h := weighted_diagonal_product hu ha hb hhor hver
  by_contra! hneg
  have hne := Nat.mul_le_mul_right (e+1) hneg
  nlinarith only [hne, h, ht, Nat.pow_pos (n := 2) hu]

private theorem next_multiplicity (g : ℕ) : 2*g+1 ≤ (g+3).choose 3 := by
  induction g with
  | zero => decide
  | succ g ih =>
    have hl := Nat.choose_le_choose 2 (show 3 ≤ g+3 by omega)
    change 3 ≤ (g+3).choose 2 at hl
    rw [show g.succ+3=(g+3)+1 by omega, Nat.choose_succ_succ' (g+3) 2]
    change 2*(g+1)+1 ≤ (g+3).choose 2+(g+3).choose 3
    omega

/-- Clearing the two-term weighted estimate leaves a polynomial with positive coefficients. -/
private theorem odd_coefficient {h k B : ℕ} (e : ℕ)
    (hh : 2 ≤ h) (hr : k+3=2*h) (hB : k ≤ B) :
    9*k*(e+k)^3 ≤ (h*(e+k)+B*e)^2*(e+9*k) := by
  obtain ⟨g, hg⟩ : ∃ g, h=g+2 := ⟨h-2, by omega⟩
  have hk : k=2*g+1 := by omega
  have hs : k ≤ (g+1)^2 := by
    rw [hk]
    nlinarith only [Nat.zero_le (g*g)]
  have hw : (g+1)*(3*e+k) ≤ h*(e+k)+B*e := by
    have hBe := Nat.mul_le_mul_right e hB
    rw [hk] at hBe
    rw [hg,hk]
    nlinarith only [hBe, Nat.zero_le g]
  have hp : 9*(e+k)^3 ≤ (3*e+k)^2*(e+9*k) := by
    nlinarith only [Nat.zero_le (4*e*k*(15*e+7*k))]
  calc
    _ = k*(9*(e+k)^3) := by ring
    _ ≤ (g+1)^2*((3*e+k)^2*(e+9*k)) := Nat.mul_le_mul hs hp
    _ = ((g+1)*(3*e+k))^2*(e+9*k) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw _)

/-- The first two nonzero tiling weights on an odd row control the Cassini error. -/
private theorem odd_weight_bound {n h k e D slack : ℕ} (hh : 2 ≤ h) (hk : 0 < k)
    (hr : k+3=2*h) (he : e+k+h=n) (hepos : 0 < e)
    (hpoly : D*k*(e+k)^3 ≤ (h*(e+k)+(h+1).choose 3*e)^2*slack) :
    D*k*e*((n-(h-1)).choose k*(n-h).choose k) ≤ (M n (k+2) k)^2*slack := by
  let a := (n-h).choose k
  let b := (n-(h-1)).choose k
  let c := (n-(h+1)).choose k
  let B := (h+1).choose 3
  let u := M n (k+2) k
  have hb : b*(e+1) = a*(e+k+1) := by
    have h₁ : n-(h-1)=n-h+1 := by omega
    have h₂ : n-h+1-k=e+1 := by omega
    have h₃ : n-h+1=e+k+1 := by omega
    simpa only [a,b,h₁,h₂,← h₃] using (Nat.choose_mul_succ_eq (n-h) k).symm
  have hc : c*(e+k)=a*e := by
    have h₁ : n-(h+1)+1=n-h := by omega
    have h₃ : n-h=e+k := by omega
    simpa only [c,a,h₁,h₃,show e+k-k=e by omega] using Nat.choose_mul_succ_eq (n-(h+1)) k
  have hterms : h*a+B*c ≤ u := by
    let f := fun i => T (k+2) i * (n-i).choose k
    have hsubset : ({h,h+1} : Finset ℕ) ⊆ Finset.range (n+1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]
      omega
    have hsum := Finset.sum_le_sum_of_subset (f := f) hsubset
    have ht : T (k+2) h = h := by
      simp only [T, if_pos (show h≤k+2 by omega), show k+2-h=h-1 by omega]
      rw [Nat.choose_symm (k := 1) (n := h) (by omega : 1≤h), Nat.choose_one_right]
    have ht' : T (k+2) (h+1) = B := by
      simp only [T, if_pos (show h+1≤k+2 by omega), show k+2-(h+1)=h+1-3 by omega]
      exact Nat.choose_symm (by omega : 3≤h+1)
    simpa only [Finset.sum_pair (by omega : h≠h+1), f, ht, ht', a, c, u, M] using hsum
  have hlower : a*(h*(e+k)+B*e) ≤ u*(e+k) := by
    calc
      _ = h*a*(e+k)+B*(a*e) := by ring
      _ = (h*a+B*c)*(e+k) := by rw [← hc]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hterms
  have hnorm : (D*k)*(e+k)*a^2 ≤ u^2*slack := by
    apply Nat.le_of_mul_le_mul_right (c := (e+k)^2) _ (by positivity)
    calc
      _ = a^2*(D*k*(e+k)^3) := by ring
      _ ≤ a^2*((h*(e+k)+B*e)^2*slack) := Nat.mul_le_mul_left _ hpoly
      _ = (a*(h*(e+k)+B*e))^2*slack := by ring
      _ ≤ (u*(e+k))^2*slack := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlower _)
      _ = _ := by ring
  have hedge : b*e ≤ a*(e+k) := by
    apply Nat.le_of_mul_le_mul_right (c := e+1) _ (by omega)
    calc
      _ = (b*(e+1))*e := by ring
      _ = (a*(e+k+1))*e := by rw [hb]
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left a (show e≤e+k by omega)]
  change D*k*e*(b*a) ≤ u^2*slack
  calc
    _ = (D*k*a)*(b*e) := by ring
    _ ≤ (D*k*a)*(a*(e+k)) := Nat.mul_le_mul_left _ hedge
    _ = (D*k)*(e+k)*a^2 := by ring
    _ ≤ _ := hnorm

private theorem odd_slack {n h k e : ℕ} (hh : 2 ≤ h) (hk : 0 < k)
    (hr : k+3=2*h) (he : e+k+h=n) (hepos : 0 < e) :
    9*k*e*((n-(h-1)).choose k*(n-h).choose k) ≤ (M n (k+2) k)^2*(e+9*k) := by
  apply odd_weight_bound hh hk hr he hepos
  apply odd_coefficient e hh hr
  have g := next_multiplicity (h-2)
  simpa only [show 2*(h-2)+1=k by omega, show h-2+3=h+1 by omega] using g

private theorem diagonal_optimal_bound (n k : ℕ) (hk : 1 ≤ k) (htop : 3*(k+1)+2 ≤ 2*n) :
    9*(k+1)*(M n (k+1) (k-1)*M n (k+3) (k+1)) < (9*k+1)*(M n (k+2) k)^2 := by
  let e := n-(k+3)/2-k
  have hu : 0 < M n (k+2) k := (diagonal_pos_iff n k).2 (by omega)
  have ha : M n (k+1) (k-1)*M n (k+2) k ≤ M n (k+1) k*M n (k+2) (k-1) := by
    simpa only [show k-1+1=k by omega] using M_minor n (k+1) (k-1)
  have hb : M n (k+2) k*M n (k+3) (k+1) ≤ M n (k+3) k*M n (k+2) (k+1) := by
    simpa only [Nat.mul_comm] using M_minor n (k+2) k
  have hver := M_newton n (k+2) k (by omega) hk (by omega)
  by_cases hp : (k+2)%2=0
  · let h := (k+2)/2
    have hk2 : k+2=2*h := by dsimp [h]; omega
    have hbound := Cassini.even_bound n h k (by omega) (by omega)
    rw [← hk2, show k+2-1=k+1 by omega] at hbound
    apply optimal_combine (t := 0) (e := e) hu ha hb (by simpa using hbound) hver
    simp
  · let h := (k+3)/2
    have hh : 2≤h := by dsimp [h]; omega
    have heq : k+3=2*h := by dsimp [h]; omega
    have hk2 : k+2=2*h-1 := by omega
    have hbound := Cassini.odd_bound n h k (by omega) (by omega)
    rw [← hk2, ← heq, show k+3-2=k+1 by omega] at hbound
    apply optimal_combine (e := e) hu ha hb hbound hver
    apply odd_slack hh hk heq
    · dsimp [e,h]; omega
    · dsimp [e]; omega

/-- The normalized log-concavity gap exceeds 8/(9(k+1)) throughout the positive support. -/
theorem wordCount_optimal_bound (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hi : k ≤ (2*n-2)/3) :
    9*(k+1)*(wordCount n (k-1)*wordCount n (k+1)) < (9*k+1)*wordCount n k^2 := by
  rw [wordCount_eq_M n (k-1) hn, wordCount_eq_M n (k+1) hn, wordCount_eq_M n k hn,
      show k-1+2=k+1 by omega]
  by_cases hint : 3*(k+1)+2 ≤ 2*n
  · exact diagonal_optimal_bound n k hk hint
  · have hz : M n (k+1+2) (k+1) = 0 := by
      have := diagonal_pos_iff n (k+1)
      omega
    rw [hz, Nat.mul_zero, Nat.mul_zero]
    exact Nat.mul_pos (by omega) (Nat.pow_pos ((diagonal_pos_iff n k).2 (by omega)))

/-- At each positive even index in the support, the normalized gap is strictly greater than one. -/
theorem wordCount_even_gap (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hi : k ≤ (2*n-2)/3) (heven : k%2 = 0) :
    (k+1)*(wordCount n (k-1)*wordCount n (k+1)) < k*wordCount n k^2 := by
  rw [wordCount_eq_M n (k-1) hn, wordCount_eq_M n (k+1) hn, wordCount_eq_M n k hn,
      show k-1+2=k+1 by omega]
  have hu : 0 < M n (k+2) k := (diagonal_pos_iff n k).2 (by omega)
  by_cases hint : 3*(k+1)+2 ≤ 2*n
  · let h := (k+2)/2
    let e := n-(k+3)/2-k
    have hk2 : k+2 = 2*h := by dsimp [h]; omega
    have hhor := Cassini.even_bound n h k (by omega) (by omega)
    rw [← hk2, show k+2-1=k+1 by omega] at hhor
    have ha : M n (k+1) (k-1)*M n (k+2) k ≤ M n (k+1) k*M n (k+2) (k-1) := by
      simpa only [show k-1+1=k by omega] using M_minor n (k+1) (k-1)
    have hb : M n (k+2) k*M n (k+3) (k+1) ≤ M n (k+3) k*M n (k+2) (k+1) := by
      simpa only [Nat.mul_comm] using M_minor n (k+2) k
    have hver := M_newton n (k+2) k (by omega) hk (by omega)
    have hbound := weighted_diagonal_product (t := 0) (e := e) hu ha hb (by simpa using hhor) hver
    by_contra! hneg
    have hmul := Nat.mul_le_mul_right (e+1) hneg
    nlinarith only [hmul, hbound, Nat.mul_pos hk (Nat.pow_pos (n := 2) hu)]
  · have hz : M n (k+1+2) (k+1) = 0 := by
      have := diagonal_pos_iff n (k+1)
      omega
    rw [hz, Nat.mul_zero, Nat.mul_zero]
    exact Nat.mul_pos hk (Nat.pow_pos hu)

private theorem tail_multiplicity (g : ℕ) : 2*g+10 ≤ (g+5).choose 3 := by
  induction g with
  | zero => decide
  | succ g ih =>
    have hl := Nat.choose_le_choose 2 (show 3 ≤ g+5 by omega)
    change 3 ≤ (g+5).choose 2 at hl
    rw [show g.succ+5=g+5+1 by omega, Nat.choose_succ_succ' (g+5) 2]
    change 2*(g+1)+10 ≤ (g+5).choose 2+(g+5).choose 3
    omega

/-- Two tiling terms suffice for the stronger constant at all odd indices k ≥ 5. -/
private theorem tail_coefficient {h k : ℕ} (e : ℕ) (hh : 4 ≤ h) (hr : k+3=2*h) :
    25*k*(e+k)^3 ≤ (h*(e+k)+(h+1).choose 3*e)^2*(e+25*k) := by
  obtain ⟨g, hg⟩ : ∃ g, h=g+4 := ⟨h-4, by omega⟩
  have hk : k=2*g+5 := by omega
  have hB : 2*h+2 ≤ (h+1).choose 3 := by
    simpa only [hg, show 2*(g+4)+2=2*g+10 by omega] using tail_multiplicity g
  have hs : 4*k ≤ (h+1)^2 := by
    rw [hg,hk]
    nlinarith only [Nat.zero_le (g*g), Nat.zero_le g]
  have hw : (h+1)*(5*e+k) ≤ 2*(h*(e+k)+(h+1).choose 3*e) := by
    have he := Nat.mul_le_mul_right e (show 5*(h+1) ≤ 2*(h+(h+1).choose 3) by omega)
    have hk' := Nat.mul_le_mul_right k (show h+1 ≤ 2*h by omega)
    nlinarith only [he, hk']
  have hp : 25*(e+k)^3 ≤ (5*e+k)^2*(e+25*k) := by
    nlinarith only [Nat.zero_le (e*k*(560*e+176*k))]
  apply Nat.le_of_mul_le_mul_right (c := 4) _ (by decide)
  calc
    _ = (4*k)*(25*(e+k)^3) := by ring
    _ ≤ (h+1)^2*((5*e+k)^2*(e+25*k)) := Nat.mul_le_mul hs hp
    _ = ((h+1)*(5*e+k))^2*(e+25*k) := by ring
    _ ≤ (2*(h*(e+k)+(h+1).choose 3*e))^2*(e+25*k) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw _)
    _ = _ := by ring

private theorem diagonal_tail_odd (n k : ℕ) (hk : 5 ≤ k) (hp : k%2=1)
    (htop : 3*(k+1)+2 ≤ 2*n) :
    25*(k+1)*(M n (k+1) (k-1)*M n (k+3) (k+1)) < (25*k+1)*(M n (k+2) k)^2 := by
  let h := (k+3)/2
  let e := n-h-k
  have heq : k+3=2*h := by dsimp [h]; omega
  have hu : 0 < M n (k+2) k := (diagonal_pos_iff n k).2 (by omega)
  have ha : M n (k+1) (k-1)*M n (k+2) k ≤ M n (k+1) k*M n (k+2) (k-1) := by
    simpa only [show k-1+1=k by omega] using M_minor n (k+1) (k-1)
  have hb : M n (k+2) k*M n (k+3) (k+1) ≤ M n (k+3) k*M n (k+2) (k+1) := by
    simpa only [Nat.mul_comm] using M_minor n (k+2) k
  have hhor := Cassini.odd_bound n h k (by omega) (by omega)
  rw [← show k+2=2*h-1 by omega, ← heq, show k+3-2=k+1 by omega] at hhor
  have hver := M_newton n (k+2) k (by omega) (by omega) (by omega)
  have hrect := weighted_diagonal_product (e := e) hu ha hb hhor hver
  have hslack := odd_weight_bound (n := n) (by omega : 2 ≤ h) (by omega : 0 < k) heq
    (by dsimp [e]; omega : e+k+h=n) (by dsimp [e,h]; omega : 0 < e)
    (tail_coefficient e (by omega) heq)
  by_contra! hneg
  have hne := Nat.mul_le_mul_right (e+1) hneg
  nlinarith only [hne, hrect, hslack, Nat.pow_pos (n := 2) hu]

/-- Removing k=1 raises the strict uniform lower bound for the normalized gap to 61/64. -/
theorem wordCount_tail_bound (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hi : k ≤ (2*n-2)/3) :
    64*(k+1)*(wordCount n (k-1)*wordCount n (k+1)) < (64*k+3)*wordCount n k^2 := by
  by_cases heven : k%2 = 0
  · have hev := wordCount_even_gap n k hn (by omega) hi heven
    nlinarith only [hev, Nat.zero_le (wordCount n k^2)]
  by_cases hthree : k = 3
  · subst k
    exact wordCount_third_bound n hn hi
  rw [wordCount_eq_M n (k-1) hn, wordCount_eq_M n (k+1) hn, wordCount_eq_M n k hn,
      show k-1+2=k+1 by omega]
  by_cases hint : 3*(k+1)+2 ≤ 2*n
  · have hstrong := diagonal_tail_odd n k (by omega) (by omega) hint
    nlinarith only [hstrong, Nat.zero_le (M n (k+2) k ^ 2)]
  · have hz : M n (k+1+2) (k+1) = 0 := by
      have := diagonal_pos_iff n (k+1)
      omega
    rw [hz, Nat.mul_zero, Nat.mul_zero]
    exact Nat.mul_pos (by omega) (Nat.pow_pos ((diagonal_pos_iff n k).2 (by omega)))

end Patterns
