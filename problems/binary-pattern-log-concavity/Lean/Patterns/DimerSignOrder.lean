import Patterns.DimerSignLevels

/-!
# Order the factors by the sign of the multiplicity difference

A nonpositive total remains nonpositive when every positive term
gets a weight no larger than the weight at any negative term.
An involution will pair the two tilings before this lemma is applied.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {S : Finset ℤ} {f g : ℤ → ℝ}

theorem sign_sum (hf : ∀ i ∈ S, 0 ≤ f i) (ht : (∑ i ∈ S, g i) ≤ 0)
    (ho : ∀ i ∈ S, ∀ j ∈ S, 0 < g i → g j < 0 → f i ≤ f j) :
    (∑ i ∈ S, g i * f i) ≤ 0 := by
  let T := S.filter fun i => 0 < g i
  by_cases h : T.Nonempty
  · obtain ⟨j,hj,hm⟩ := exists_max_image T f h
    obtain ⟨hu,hv⟩ := mem_filter.mp hj
    calc
      _ ≤ ∑ i ∈ S, g i * f j := by
        apply sum_le_sum
        intro i hi
        rcases lt_trichotomy (g i) 0 with hn|hn|hn
        · exact mul_le_mul_of_nonpos_left (ho j hu i hi hv hn) hn.le
        · rw [hn,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (hm i (mem_filter.mpr ⟨hi,hn⟩)) hn.le
      _ ≤ 0 := by
        rw [← sum_mul]
        exact mul_nonpos_of_nonpos_of_nonneg ht (hf j hu)
  apply sum_nonpos
  intro i hi
  exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt fun hh =>
    h ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩) (hf i hi)

theorem reflected (c : ℤ) (hs : ∀ i ∈ S, c-i ∈ S) (g : ℤ → ℝ) :
    (∑ i ∈ S, g (c-i)) = ∑ i ∈ S, g i := by
  refine sum_bij' (fun i _ => c-i) (fun i _ => c-i) hs hs ?_ ?_ ?_
  · exact fun i _ => sub_sub_cancel _ _
  · exact fun i _ => sub_sub_cancel _ _
  exact fun _ _ => rfl

theorem paired_sum (c : ℤ) (hs : ∀ i ∈ S, c-i ∈ S)
    (hf : ∀ i ∈ S, 0 ≤ f i) (ht : (∑ i ∈ S, g i) ≤ 0)
    (he : ∀ i, f (c-i)=f i)
    (ho : ∀ i ∈ S, ∀ j ∈ S, 0 < g i+g (c-i) → g j+g (c-j) < 0 → f i ≤ f j) :
    (∑ i ∈ S, g i * f i) ≤ 0 := by
  have h₀ : (∑ i ∈ S, (g i + g (c-i))) ≤ 0 := by
    rw [sum_add_distrib,reflected c hs g]
    exact add_nonpos ht ht
  have hu := sign_sum hf h₀ ho
  have hv := reflected c hs (fun i => g i * f i)
  simp only [he] at hv
  simp only [add_mul,sum_add_distrib,hv] at hu
  linarith

end Patterns.Weighted.DimerSign
