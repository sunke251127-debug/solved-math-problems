import Patterns.Diagonal
import Patterns.Newton
import Patterns.Cassini

namespace Patterns

/-- Clear the two adjacent-minor bounds and the degree factors in Newton's inequality. -/
private theorem quantitative_combine {x l u a b v w t k e : ℕ}
    (hu : 0 < u) (hk : 0 < k) (ha : l*u ≤ a*v) (hb : u*x ≤ b*w)
    (hhor : a*b ≤ u^2+t) (hver : v*w*(k+1)*(e+1) ≤ u^2*k*e)
    (ht : t*(3*k)*(e+1) ≤ u^2*(k+e+1)) :
    3*(k+1)*(l*x) < (3*k+1)*u^2 := by
  have hrect := Nat.mul_le_mul ha hb
  have hbound := Nat.mul_le_mul hhor hver
  have h : l*x*(k+1)*(e+1) ≤ (u^2+t)*k*e := by
    apply Nat.le_of_mul_le_mul_right (c := u^2) _ (Nat.pow_pos hu)
    calc
      _ ≤ (a*b)*(v*w*(k+1)*(e+1)) := by
        have := Nat.mul_le_mul_right ((k+1)*(e+1)) hrect
        nlinarith only [this]
      _ ≤ _ := by nlinarith only [hbound]
  have hte : t*(3*k)*e ≤ u^2*(k+e+1) :=
    (Nat.mul_le_mul_left (t*(3*k)) (Nat.le_succ e)).trans ht
  have hku : 0 < k*u^2 := Nat.mul_pos hk (Nat.pow_pos hu)
  by_contra! hneg
  have hne := Nat.mul_le_mul_right (e+1) hneg
  nlinarith only [hne, h, hte, hku]

private theorem quantitative_odd_weight {n h k e u : ℕ}
    (hk : 0 < k) (hr : k+3=2*h) (he : e+k+h=n)
    (hlower : h*(n-h).choose k ≤ u) :
    ((n-(h-1)).choose k * (n-h).choose k)*(3*k)*(e+1) ≤ u^2*(k+e+1) := by
  let a := (n-h).choose k
  let b := (n-(h-1)).choose k
  have hb : b*(e+1) = a*(k+e+1) := by
    have h₁ : n-(h-1) = n-h+1 := by omega
    have h₂ : n-h+1-k = e+1 := by omega
    have h₃ : n-h+1 = k+e+1 := by omega
    simpa only [a,b,h₁,h₂,← h₃] using (Nat.choose_mul_succ_eq (n-h) k).symm
  have hk3 : 3*k ≤ h*h := by
    by_cases h3 : 3 ≤ h
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h3
      rw [hj] at hr ⊢
      nlinarith only [hr,Nat.zero_le (j*j)]
    · have hh2 : h=2 := by omega
      rw [hh2] at hr ⊢
      omega
  have hsq := Nat.mul_le_mul hlower hlower
  change (b*a)*(3*k)*(e+1) ≤ u^2*(k+e+1)
  calc
    _ = (b*(e+1))*a*(3*k) := by ring
    _ = (3*k)*(a*a)*(k+e+1) := by rw [hb]; ring
    _ ≤ (h*h)*(a*a)*(k+e+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk3)
    _ = (h*a)*(h*a)*(k+e+1) := by ring
    _ ≤ _ := by simpa only [a,pow_two] using Nat.mul_le_mul_right (k+e+1) hsq

/-- A multiplicative strengthening, uniform in the word length, on the interior diagonal. -/
theorem diagonal_quantitative (n k : ℕ) (hk : 1 ≤ k) (htop : 3*(k+1)+2 ≤ 2*n) :
    3*(k+1)*(M n (k+1) (k-1)*M n (k+3) (k+1)) < (3*k+1)*(M n (k+2) k)^2 := by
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
    apply quantitative_combine (t := 0) (e := e) hu hk ha hb (by simpa using hbound) hver
    simp
  · let h := (k+3)/2
    have hh : 0<h := by dsimp [h]; omega
    have heq : k+3=2*h := by dsimp [h]; omega
    have hk2 : k+2=2*h-1 := by omega
    have hbound := Cassini.odd_bound n h k hh (by omega)
    rw [← hk2, ← heq, show k+3-2=k+1 by omega] at hbound
    apply quantitative_combine (e := e) hu hk ha hb hbound hver
    apply quantitative_odd_weight hk heq
    · dsimp [e,h]; omega
    · have hm : h ∈ Finset.range (n+1) := Finset.mem_range.mpr (by dsimp [h]; omega)
      have ht : T (k+2) h = h := by
        simp only [T, if_pos (show h≤k+2 by omega), show k+2-h=h-1 by omega]
        rw [Nat.choose_symm (k := 1) (n := h) (by omega : 1≤h), Nat.choose_one_right]
      unfold M
      simpa only [ht] using Finset.single_le_sum
        (f := fun m => T (k+2) m * (n-m).choose k) (fun i _ => Nat.zero_le _) hm

end Patterns
