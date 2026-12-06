import Patterns.Basic

namespace Patterns

theorem T_pos_iff (r m : ℕ) : 0 < T r m ↔ m ≤ r ∧ r ≤ 2*m := by
  by_cases h : m ≤ r
  · rw [T, if_pos h, Nat.pos_iff_ne_zero, Nat.choose_ne_zero_iff]
    simp only [h, true_and]
    omega
  · simp [T, h]

theorem diagonal_pos_iff (n k : ℕ) : 0 < M n (k+2) k ↔ 3*k+2 ≤ 2*n := by
  rw [M, Finset.sum_pos_iff]
  constructor
  · rintro ⟨m, hm, hp⟩
    have hmn := Finset.mem_range.mp hm
    have ht := Nat.pos_of_mul_pos_right hp
    have hc := Nat.pos_of_mul_pos_left hp
    have h := (T_pos_iff _ _).mp ht
    have hs := Nat.choose_ne_zero_iff.mp (Nat.ne_of_gt hc)
    omega
  · intro h
    let m := (k+3)/2
    have hm : m ≤ n := by dsimp [m]; omega
    refine ⟨m, Finset.mem_range.mpr (by omega), Nat.mul_pos ?_ (Nat.choose_pos ?_)⟩
    · apply (T_pos_iff _ _).mpr
      dsimp [m]; omega
    · dsimp [m]; omega

theorem T_step (r m : ℕ) (hm : m ≤ r) :
    T (r+1) m * (r+1-m) = T r m * (2*m-r) := by
  have hm' : m ≤ r+1 := by omega
  simp only [T, if_pos hm, if_pos hm']
  have h₁ : r+1-m = r-m+1 := by omega
  have h₂ : m-(r-m) = 2*m-r := by omega
  simpa only [h₁, h₂] using Nat.choose_succ_right_eq m (r-m)

private theorem compare_ratios {a b c d u v p q : ℕ}
    (hu : 0 < u) (hv : v ≤ u) (hp : p ≤ q)
    (hb : b*u = a*p) (hd : d*v = c*q) : b*c ≤ a*d := by
  apply Nat.le_of_mul_le_mul_right (c := u) _ hu
  calc
    b*c*u = (b*u)*c := by ring
    _ = (a*p)*c := by rw [hb]
    _ ≤ (a*q)*c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
    _ = a*(d*v) := by rw [hd]; ring
    _ ≤ a*d*u := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hv

theorem T_minor (r i j : ℕ) (hij : i ≤ j) :
    T (r+1) i * T r j ≤ T r i * T (r+1) j := by
  by_cases hj : j ≤ r
  · exact compare_ratios (u := r+1-i) (v := r+1-j)
      (p := 2*i-r) (q := 2*j-r) (by omega) (by omega) (by omega)
      (T_step r i (by omega)) (T_step r j hj)
  · simp [T, hj]

private theorem choose_minor (n s i j : ℕ) (hij : i ≤ j) :
    (n-j).choose (s+1) * (n-i).choose s ≤ (n-j).choose s * (n-i).choose (s+1) :=
  compare_ratios (u := s+1) (v := s+1) (p := n-j-s) (q := n-i-s)
    (by omega) (by omega) (by omega) (Nat.choose_succ_right_eq _ _) (Nat.choose_succ_right_eq _ _)

private theorem rearrange {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    a*d+b*c ≤ a*c+b*d := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hcd
  nlinarith only [Nat.zero_le (x*y)]

/-- The adjacent reverse two-by-two minor of the run array. -/
theorem M_minor (n r s : ℕ) :
    M n r s * M n (r+1) (s+1) ≤ M n r (s+1) * M n (r+1) s := by
  let a := T r
  let b := T (r+1)
  let c := fun i => (n-i).choose s
  let d := fun i => (n-i).choose (s+1)
  have ordered (i j : ℕ) (hij : i ≤ j) :
      a i*c i*(b j*d j) + b i*d i*(a j*c j) ≤
      a i*d i*(b j*c j) + b i*c i*(a j*d j) := by
    have ht : b i*a j ≤ a i*b j := T_minor r i j hij
    have hc : c i*d j ≤ d i*c j := by
      simpa only [c,d,Nat.mul_comm] using choose_minor n s i j hij
    nlinarith only [rearrange ht hc]
  have pair (i j : ℕ) :
      a i*c i*(b j*d j) + b i*d i*(a j*c j) ≤
      a i*d i*(b j*c j) + b i*c i*(a j*d j) := by
    rcases le_total i j with h | h
    · exact ordered i j h
    · nlinarith only [ordered j i h]
  let f := Finset.range (n+1)
  have hsum := Finset.sum_le_sum (s := f) fun i _ =>
    Finset.sum_le_sum (s := f) fun j _ => pair i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  change (∑ i ∈ f, a i*c i)*(∑ i ∈ f, b i*d i) ≤
    (∑ i ∈ f, a i*d i)*(∑ i ∈ f, b i*c i)
  nlinarith only [hsum]

end Patterns
