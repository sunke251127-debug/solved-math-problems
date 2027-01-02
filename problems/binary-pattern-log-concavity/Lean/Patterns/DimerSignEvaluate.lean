import Patterns.DimerSignMove

/-!
# Evaluation of a finite coefficient convolution

Rows are functions on integer indices extended by zero.
The upper bound on the total degree can be smaller than
the sum of the two individual evaluation cutoffs.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {f g : ℤ → ℝ} {n : ℕ}

def evaluate (n : ℕ) (f : ℤ → ℝ) (z : ℝ) := ∑ i ∈ range (n+1), f i * z^i

def Supported (f : ℤ → ℝ) (n : ℕ) :=
  ∀ i, f i ≠ 0 → 0 ≤ i ∧ i ≤ n

theorem extend_sum (hf : Supported f n) (hg : Supported g n) (t : ℤ) :
    convolve t f g = ∑ i ∈ range (n+1), f i * g (t-i) := by
  let S := Icc 0 (max t (n:ℤ))
  calc
    _ = ∑ i ∈ S, f i * g (t-i) := by
      unfold convolve
      apply sum_subset
      · intro i hi
        rw [mem_Icc] at hi
        exact mem_Icc.mpr ⟨hi.1,hi.2.trans (le_max_left _ _)⟩
      intro i hi hx
      have hu := (mem_Icc.mp hi).1
      rw [mem_Icc] at hx
      have hv : g (t-i)=0 := by
        by_contra he
        have := (hg _ he).1
        omega
      rw [hv,mul_zero]
    _ = ∑ i ∈ Icc (0:ℤ) n, f i * g (t-i) := by
      symm
      apply sum_subset
      · intro i hi
        rw [mem_Icc] at hi
        exact mem_Icc.mpr ⟨hi.1,hi.2.trans (le_max_right _ _)⟩
      intro i _ hi
      have hv : f i=0 := by
        by_contra he
        exact hi (mem_Icc.mpr (hf i he))
      rw [hv,zero_mul]
    _ = _ := by
      symm
      refine sum_bij' (fun i _ => (i:ℤ)) (fun i _ => i.toNat) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        change (i:ℤ) ∈ Icc (0:ℤ) n
        rw [mem_range] at hi
        rw [mem_Icc]
        omega
      · intro i hi
        change i.toNat ∈ range (n+1)
        rw [mem_Icc] at hi
        rw [mem_range]
        omega
      · exact fun i _ => Int.toNat_natCast _
      · exact fun i hi => Int.toNat_of_nonneg (mem_Icc.mp hi).1
      exact fun i _ => rfl

end Patterns.Weighted.DimerSign
