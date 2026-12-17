import Patterns.WeightedLimit

/-! Shift and difference identities for the weighted binomial kernel. -/

noncomputable section
namespace Patterns.Weighted

variable {Z : ℝ} (m : Model Z)

private theorem shifted_pascal (n s a : ℕ) :
    shifted (n+1) (s+1) a = shifted n (s+1) a + shifted n s a := by
  by_cases h : a ≤ n
  · simp only [shifted, if_pos h, if_pos (show a ≤ n+1 by omega),
      show n+1-a = n-a+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
    ring
  · by_cases h' : a ≤ n+1
    · have : a = n+1 := by omega
      simp [shifted, this]
    · simp [shifted, h, h']

theorem row_pascal (p n s r a : ℕ) :
    row m p (s+1) (n+1) r a = row m p (s+1) n r a + row m p s n r a := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => simp only [row, shifted_pascal]
    | 1 =>
      simp only [row, shifted_pascal, Finset.sum_add_distrib, mul_add]
      ring
    | j+2 =>
      simp only [row, ih (j+1) (by omega), ih j (by omega), Finset.sum_add_distrib, mul_add]
      ring

private theorem row_drop (p s n r a b : ℕ) :
    row m p s (n+b) r (a+b) = row m p s n r a := by
  have h (i : ℕ) : shifted (n+b) s (i+b) = shifted n s i := by
    simp [shifted, show n+b-(i+b) = n-i by omega]
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    have add (i : ℕ) : a+b+i+1 = a+i+1+b := by omega
    match r with
    | 0 => simp only [row, h]
    | 1 => simp only [row, add, h]
    | j+2 =>
      simp only [row, add, show a+b+p = a+p+b by omega, ih (j+1) (by omega), ih j (by omega)]

private theorem row_out (p s n r a : ℕ) (h : n < a) :
    row m p s n r a = 0 := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    have hz (b : ℕ) (hb : n < b) : shifted n s b = 0 := if_neg (by omega)
    match r with
    | 0 => exact hz a h
    | 1 =>
      have hu (i : ℕ) := hz (a+i+1) (by omega)
      simp [row, hu, hz a h]
    | j+2 =>
      have hu (i : ℕ) := ih (j+1) (by omega) (a+i+1) (by omega)
      simp [row, hu, ih j (by omega) (a+p) (by omega)]

theorem row_shift (p s n r a : ℕ) :
    row m p s n r a = if a ≤ n then row m p s (n-a) r 0 else 0 := by
  split
  next h => simpa [Nat.sub_add_cancel h] using row_drop m p s (n-a) r 0 a
  next h => exact row_out m p s n r a (by omega)

/-- Remove the extra boundary term from a model. -/
def bare : Model Z := {m with boundary := 0, hb := le_rfl}

def plain (p r n s : ℕ) : ℝ := row (bare m) p s n r 0

private theorem row_succ (p n s j a : ℕ) :
    row m p s n (j+1) a =
      (∑ i ∈ Finset.range p, row m p s n j (a+i+1)) +
      (if j = 0 then m.boundary * shifted n s a else m.z * row m p s n (j-1) (a+p)) := by
  cases j <;> simp [row]

private theorem boundary (p n s j a : ℕ) :
    row m p s n (j+1) a = row (bare m) p s n (j+1) a +
      m.boundary * row (bare m) p s n j a := by
  induction j using Nat.strong_induction_on generalizing a with
  | h j ih =>
    match j with
    | 0 => simp [row, bare]
    | 1 =>
      simp only [row, bare, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    | i+2 =>
      have hb : (bare m).z = m.z := rfl
      rw [show row m p s n (i+2+1) a =
        (∑ l ∈ Finset.range p, row m p s n (i+1+1) (a+l+1)) +
          m.z * row m p s n (i+1) (a+p) by rw [row]]
      simp only [ih (i+1) (by omega), ih i (by omega), Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [show row (bare m) p s n (i+2+1) a =
        (∑ l ∈ Finset.range p, row (bare m) p s n (i+2) (a+l+1)) +
          m.z * row (bare m) p s n (i+1) (a+p) by rw [row, hb]]
      rw [show row (bare m) p s n (i+2) a =
        (∑ l ∈ Finset.range p, row (bare m) p s n (i+1) (a+l+1)) +
          m.z * row (bare m) p s n i (a+p) by rw [row, hb]]
      ring

theorem row_decomp (p n s r : ℕ) :
    row m p s n r 0 = plain m p r n s +
      (if r = 0 then 0 else m.boundary * plain m p (r-1) n s) := by
  cases r with
  | zero => simp [plain, row]
  | succ j => simpa only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, plain]
                  using boundary m p n s j 0

theorem plain_init (p r s : ℕ) (hp : 1 ≤ p) :
    plain m p r 0 s = if r = 0 ∧ s = 0 then 1 else 0 := by
  have hu (j i : ℕ) := row_out (bare m) p s 0 j (i+1) (by omega)
  cases r with
  | zero => cases s <;> simp [plain, row, shifted]
  | succ j =>
    unfold plain
    rw [row_succ]
    simp only [hu, Finset.sum_const_zero, zero_add, Nat.succ_ne_zero, false_and, if_false]
    split
    next => simp [bare]
    next => rw [row_out _ _ _ _ _ _ (by omega), mul_zero]

theorem plain_pascal (p j n s : ℕ) :
    plain m p j (n+1) (s+1) = plain m p j n (s+1) + plain m p j n s :=
  row_pascal (bare m) p n s j 0

/-- The shift p subtracts the formerly unmarked long block and adds its
marked version one score later. -/
theorem plain_step (p n j s : ℕ) (hj : j ≤ s) :
    plain m p (j+1) (n+1) s + (if p ≤ n then plain m p j (n-p) s else 0) =
      plain m p (j+1) n s + plain m p j n s +
      (if j = 0 then 0 else m.z * (if p ≤ n then plain m p (j-1) (n-p) (s-1) else 0)) := by
  let R (n i : ℕ) := row (bare m) p s n j i
  have he : (∑ i ∈ Finset.range p, R (n+1) (0+i+1)) + R n p =
      (∑ i ∈ Finset.range p, R n (0+i+1)) + R n 0 := by
    have hr (i : ℕ) : R (n+1) (i+1) = R n i := by
      exact row_drop (bare m) p s n j i 1
    simp only [hr, zero_add, ← Finset.sum_range_succ, ← Finset.sum_range_succ']
  have hv (r u : ℕ) := row_shift (bare m) p u n r p
  unfold plain
  rw [row_succ, row_succ, ← hv j s, ← hv (j-1) (s-1)]
  simp only [zero_add] at he ⊢
  dsimp only [R] at he
  split
  next =>
    rw [show (bare m).boundary = 0 by rfl, zero_mul, zero_mul]
    linarith only [he]
  next h =>
    obtain ⟨l, rfl⟩ : ∃ l, s=l+1 := ⟨s-1, by omega⟩
    rw [row_pascal (bare m) p n l (j-1) p, Nat.add_one_sub_one,
      show (bare m).z = m.z by rfl]
    linarith only [he]

end Patterns.Weighted
