import Patterns.DimerSignTiling
import Patterns.DimerSignLevels

/-!
# The tiling pairs before weighting the available length

Keep the total number of dimers fixed. The recurrence for the
second tiling gives a recurrence for the sum, with the upper
endpoint included even when the total number is zero.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {a b : ℤ}

def massAt (a b t : ℤ) := ∑ i ∈ Icc 0 t, W a i * W b (t-i)

theorem W_zero (ha : 0 ≤ a) : W a 0 = 1 := by
  simp [W,bin,ha]

theorem W_rec (ha : 0 ≤ a) (i : ℤ) :
    W (a+1) i = W a i + W (a-1) (i-1) := by
  rcases lt_trichotomy i 0 with hi|rfl|hi
  · rw [W_out (.inl hi),W_out (.inl hi),W_out (.inl (by omega : i-1 < 0)),add_zero]
  · rw [W_zero (by omega : 0 ≤ a+1),W_zero ha,W_out (.inl (by omega)),add_zero]
  rw [W,W,W,show a+1-i=a-i+1 by omega,show a-1-(i-1)=a-i by omega]
  have he := pascal (a-i) (i-1) (by omega)
  rw [sub_add_cancel,add_comm (bin (a-i) (i-1))] at he
  exact he

theorem mass_swap (a b t : ℤ) : massAt a b t = massAt b a t := by
  unfold massAt
  refine sum_bij' (fun i _ => t-i) (fun i _ => t-i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    change t-i ∈ Icc 0 t
    rw [mem_Icc] at hi ⊢
    omega
  · intro i hi
    change t-i ∈ Icc 0 t
    rw [mem_Icc] at hi ⊢
    omega
  · exact fun i _ => sub_sub_cancel _ _
  · exact fun i _ => sub_sub_cancel _ _
  intro i _
  change W a i * W b (t-i) = W b (t-i) * W a (t-(t-i))
  rw [sub_sub_cancel,mul_comm]

theorem mass_step (a : ℤ) (hb : 0 ≤ b) (t : ℤ) :
    massAt a (b+1) t = massAt a b t + massAt a (b-1) (t-1) := by
  unfold massAt
  simp only [W_rec hb,mul_add,sum_add_distrib]
  apply congrArg (fun z => (∑ i ∈ Icc 0 t, W a i * W b (t-i)) + z)
  have hsub : Icc 0 (t-1) ⊆ Icc 0 t := by
    intro i hi
    rw [mem_Icc] at hi ⊢
    omega
  calc
    _ = ∑ i ∈ Icc 0 t, W a i * W (b-1) (t-1-i) := by
      refine sum_congr rfl ?_
      intro i _
      rw [show t-i-1=t-1-i by omega]
    _ = _ := by
      symm
      refine sum_subset hsub ?_
      intro i hi ht
      rw [mem_Icc] at hi ht
      rw [W_out (.inl (by omega : t-1-i < 0)),mul_zero]

end Patterns.Weighted.DimerSign
