import Patterns.DimerSignMass

/-!
# Extend both coefficient sums to the same interval

The outer pair uses the left index i-1. Two padded endpoints
allow reflection without ever truncating a nonzero term.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {t h i : ℤ}

def span (h t : ℤ) := Icc (-1-h) (t+1)

def raw (a b t i : ℤ) := W a i * W b (t-i)

theorem in_span (h t : ℤ) : ∀ i ∈ span h t, t-h-i ∈ span h t := by
  intro i hi
  rw [span,mem_Icc] at hi ⊢
  omega

theorem raw_out (a b : ℤ) (hi : i ∉ Icc 0 t) : raw a b t i = 0 := by
  rw [mem_Icc] at hi
  rcases lt_or_ge i 0 with hn|hn
  · rw [raw,W_out (.inl hn),zero_mul]
  rw [raw,W_out (.inl (by omega : t-i < 0)),mul_zero]

theorem pad (hh : 0 ≤ h) {f : ℤ → ℝ} (hf : ∀ i, i ∉ Icc 0 t → f i = 0) :
    (∑ i ∈ span h t, f i) = ∑ i ∈ Icc 0 t, f i := by
  symm
  apply sum_subset
  · intro i hi
    rw [mem_Icc] at hi
    rw [span,mem_Icc]
    omega
  exact fun i _ hi => hf i hi

theorem shifted_pad (hh : 0 ≤ h) {f : ℤ → ℝ} (hf : ∀ i, i ∉ Icc 0 t → f i = 0) :
    (∑ i ∈ span h t, f (i-1)) = ∑ i ∈ Icc 0 t, f i := by
  calc
    _ = ∑ i ∈ Icc 1 (t+1), f (i-1) := by
      symm
      apply sum_subset
      · intro i hi
        rw [mem_Icc] at hi
        rw [span,mem_Icc]
        omega
      intro i _ hi
      apply hf
      rw [mem_Icc] at hi ⊢
      omega
    _ = _ := by
      refine sum_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        change i-1 ∈ Icc 0 t
        rw [mem_Icc] at hi ⊢
        omega
      · intro i hi
        change i+1 ∈ Icc 1 (t+1)
        rw [mem_Icc] at hi ⊢
        omega
      · exact fun _ _ => sub_add_cancel _ _
      · exact fun _ _ => add_sub_cancel_right _ _
      exact fun _ _ => rfl

end Patterns.Weighted.DimerSign
