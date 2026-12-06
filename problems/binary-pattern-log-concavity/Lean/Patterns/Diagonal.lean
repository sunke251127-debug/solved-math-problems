import Patterns.Matrix

namespace Patterns

/-- Compare the two adjacent minors and clear the Newton denominators. -/
private theorem combine {x l u a b v w t s e : ℕ}
    (hu : 0 < u) (ha : l*u ≤ a*v) (hb : u*x ≤ b*w)
    (hhor : a*b ≤ u^2+t)
    (hver : v*w*(s+1)*(e+1) ≤ u^2*s*e)
    (ht : t*s*e < u^2*(s+e+1)) : l*x < u^2 := by
  have hrect := Nat.mul_le_mul ha hb
  have hbound := Nat.mul_le_mul hhor hver
  have step : (l*x*u^2)*((s+1)*(e+1)) ≤
      (u^2+t)*(u^2*s*e) := by
    calc
      _ ≤ (a*b)*(v*w*(s+1)*(e+1)) := by
        have := Nat.mul_le_mul_right ((s+1)*(e+1)) hrect
        nlinarith only [this]
      _ ≤ _ := hbound
  have hstrict := Nat.mul_lt_mul_of_pos_left ht (Nat.pow_pos (n := 2) hu)
  by_contra! h
  have hlow := Nat.mul_le_mul_right (u^2*((s+1)*(e+1))) h
  nlinarith only [step,hstrict,hlow]

private theorem odd_slack {n h s e u : ℕ} (hh : 0 < h) (hs : s+3 = 2*h)
    (he : e+s+h=n) (hU : h*(n-h).choose s ≤ u) :
    ((n-(h-1)).choose s * (n-h).choose s)*s*e < u^2*(s+e+1) := by
  let a := (n-h).choose s
  let b := (n-(h-1)).choose s
  have hapos : 0 < a := Nat.choose_pos (by omega)
  have hbpos : 0 < b := Nat.choose_pos (by omega)
  have hb : b*(e+1) = a*(s+e+1) := by
    have h₁ : n-(h-1) = n-h+1 := by omega
    have h₂ : n-h+1-s = e+1 := by omega
    have h₃ : n-h+1 = s+e+1 := by omega
    simpa only [a,b,h₁,h₂,← h₃] using (Nat.choose_mul_succ_eq (n-h) s).symm
  have hl : s < h*h := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ h by omega)
    rw [hj] at hs ⊢
    nlinarith only [hs,Nat.zero_le (j*j)]
  have hse : s*e < (h*h)*(e+1) := by
    have := Nat.mul_le_mul_right e hl.le
    nlinarith only [this,hl]
  have hsq := Nat.mul_le_mul hU hU
  change b*a*s*e < u^2*(s+e+1)
  calc
    _ = (b*a)*(s*e) := by ring
    _ < (b*a)*(h*h*(e+1)) := Nat.mul_lt_mul_of_pos_left hse (Nat.mul_pos hbpos hapos)
    _ = (h*a)*(h*a)*(s+e+1) := by
      calc
        _ = (b*(e+1))*(a*h*h) := by ring
        _ = _ := by rw [hb]; ring
    _ ≤ _ := by simpa [a,pow_two] using Nat.mul_le_mul_right (s+e+1) hsq

/-- Arithmetic assembly of the two Cassini estimates with the row's Newton inequality. -/
theorem diagonal_of_bounds (n k : ℕ) (hk : 1 ≤ k) (hk' : 3*(k+1)+2 ≤ 2*n)
    (hNewton : M n (k+2) (k-1)*M n (k+2) (k+1)*(k+1)*(n-(k+3)/2-k+1)
      ≤ M n (k+2) k ^2*k*(n-(k+3)/2-k))
    (hEven : ∀ h : ℕ, k+2=2*h →
      M n (2*h-1) k*M n (2*h+1) k ≤ M n (2*h) k ^2)
    (hOdd : ∀ h : ℕ, k+2=2*h-1 → 0<h →
      M n (2*h-2) k*M n (2*h) k ≤ M n (2*h-1) k ^2+
        (n-(h-1)).choose k*(n-h).choose k) :
    M n (k+1) (k-1)*M n (k+3) (k+1) < M n (k+2) k ^2 := by
  let e := n-(k+3)/2-k
  have hu : 0 < M n (k+2) k := (diagonal_pos_iff n k).2 (by omega)
  have ha : M n (k+1) (k-1)*M n (k+2) k ≤ M n (k+1) k*M n (k+2) (k-1) := by
    simpa only [show k-1+1=k by omega] using M_minor n (k+1) (k-1)
  have hb : M n (k+2) k*M n (k+3) (k+1) ≤ M n (k+3) k*M n (k+2) (k+1) := by
    simpa only [Nat.mul_comm] using M_minor n (k+2) k
  by_cases hp : (k+2)%2=0
  · let h := (k+2)/2
    have hk2 : k+2=2*h := by dsimp [h]; omega
    have hbound := hEven h hk2
    rw [← hk2, show k+2-1=k+1 by omega] at hbound
    exact combine (t := 0) (s := k) (e := e) hu ha hb (by simpa using hbound)
      hNewton (by simp; positivity)
  · let h := (k+3)/2
    have hh : 0<h := by dsimp [h]; omega
    have heq : k+3=2*h := by dsimp [h]; omega
    have hk2 : k+2=2*h-1 := by omega
    have hbound := hOdd h hk2 hh
    rw [← hk2, ← heq, show k+3-2=k+1 by omega] at hbound
    apply combine (s := k) (e := e) hu ha hb hbound hNewton
    apply odd_slack hh heq
    · dsimp [e,h]; omega
    · have hm : h ∈ Finset.range (n+1) := Finset.mem_range.mpr (by dsimp [h]; omega)
      have ht : T (k+2) h = h := by
        have hk' : k+2-h=h-1 := by omega
        simp only [T, if_pos (show h≤k+2 by omega), hk']
        rw [Nat.choose_symm (k := 1) (n := h) (by omega : 1≤h), Nat.choose_one_right]
      unfold M
      simpa only [ht] using Finset.single_le_sum
        (f := fun m => T (k+2) m * (n-m).choose k) (fun i _ => Nat.zero_le _) hm

end Patterns
