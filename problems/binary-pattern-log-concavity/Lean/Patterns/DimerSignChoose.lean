import Patterns.WeightedRows

/-!
# Binomial coefficients with integer indices

All out-of-support coefficients are zero. The horizontal step
therefore holds at both ends of the support as well as inside it.
The vertical and diagonal steps below also allow a zero top index.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {n j : ℤ}

def bin (n j : ℤ) : ℝ :=
  if 0 ≤ j ∧ j ≤ n then (n.toNat.choose j.toNat : ℝ) else 0

theorem bin_nonneg (n j : ℤ) : 0 ≤ bin n j := by
  unfold bin
  split <;> positivity

theorem bin_out (h : j < 0 ∨ n < j) : bin n j = 0 := by
  rw [bin,if_neg (by omega)]

theorem bin_pos (hj : 0 ≤ j) (hn : j ≤ n) : 0 < bin n j := by
  rw [bin,if_pos ⟨hj,hn⟩]
  exact_mod_cast Nat.choose_pos (by omega : j.toNat ≤ n.toNat)

theorem bin_nat (b i : ℕ) : bin b i = (b.choose i : ℝ) := by
  by_cases h : i ≤ b
  · simp [bin,h]
  rw [bin_out (.inr (by omega)),Nat.choose_eq_zero_of_lt (by omega : b < i),Nat.cast_zero]

theorem horizontal (n j : ℤ) :
    bin n (j+1) * ((j:ℝ)+1) = bin n j * ((n:ℝ)-j) := by
  rcases lt_trichotomy j (-1) with h|rfl|h
  · rw [bin_out (by omega : j+1 < 0 ∨ n < j+1),bin_out (.inl (by omega : j < 0)),
      zero_mul,zero_mul]
  · rw [bin_out (.inl (by omega : (-1:ℤ) < 0))]
    push_cast
    ring
  rcases lt_or_ge n j with h'|h'
  · rw [bin_out (.inr (by omega : n < j+1)),bin_out (.inr h'),zero_mul,zero_mul]
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, j=(i:ℤ) := ⟨j.toNat,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, n=(b:ℤ) := ⟨n.toNat,by omega⟩
  rw [show (i:ℤ)+1=((i+1:ℕ):ℤ) by omega,bin_nat,bin_nat]
  push_cast
  have ht : i ≤ b := by omega
  have he := congrArg (fun b : ℕ => (b:ℝ)) (Nat.choose_succ_right_eq b i)
  dsimp only at he
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ht] at he
  push_cast at he
  exact he

theorem diagonal (n j : ℤ) :
    bin (n+1) (j+1) * ((j:ℝ)+1) = bin n j * ((n:ℝ)+1) := by
  rcases lt_trichotomy j (-1) with h|rfl|h
  · rw [bin_out (.inl (by omega : j+1 < 0)),bin_out (.inl (by omega : j < 0)),
      zero_mul,zero_mul]
  · rw [bin_out (.inl (by omega : (-1:ℤ) < 0))]
    push_cast
    ring
  rcases lt_or_ge n j with h'|h'
  · rw [bin_out (.inr (by omega : n+1 < j+1)),bin_out (.inr h'),zero_mul,zero_mul]
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, j=(i:ℤ) := ⟨j.toNat,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, n=(b:ℤ) := ⟨n.toNat,by omega⟩
  rw [show (i:ℤ)+1=((i+1:ℕ):ℤ) by omega,show (b:ℤ)+1=((b+1:ℕ):ℤ) by omega,
    bin_nat,bin_nat,mul_comm (b.choose i:ℝ)]
  exact_mod_cast (Nat.add_one_mul_choose_eq b i).symm

theorem vertical (n j : ℤ) :
    bin (n-1) j * (n:ℝ) = bin n j * ((n:ℝ)-j) := by
  have h := diagonal (n-1) j
  rw [sub_add_cancel,Int.cast_sub,Int.cast_one,sub_add_cancel] at h
  exact h.symm.trans (horizontal n j)

theorem pascal (n j : ℤ) (hj : 0 ≤ j) :
    bin (n+1) (j+1) = bin n j + bin n (j+1) := by
  have hp : 0 < (j:ℝ)+1 := by
    have : 0 ≤ (j:ℝ) := by exact_mod_cast hj
    positivity
  apply mul_right_cancel₀ hp.ne'
  rw [diagonal,add_mul,horizontal]
  ring

end Patterns.Weighted.DimerSign
