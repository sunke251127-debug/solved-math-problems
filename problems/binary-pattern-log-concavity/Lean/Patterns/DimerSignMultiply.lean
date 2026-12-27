import Patterns.DimerSignEvaluate

/-!
# Collecting equal total degrees

After fixing one index, shift the other by that index. The
discarded terms at both ends of the range vanish by support.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {f g : ℤ → ℝ} {n : ℕ}

theorem shifted_sum (hg : Supported g n) {i : ℕ} (hi : i ≤ n)
    (ht : ∀ j, g j ≠ 0 → (i:ℤ)+j ≤ n) (z : ℝ) :
    (∑ t ∈ range (n+1), g ((t:ℤ)-i) * z^t) = z^i * evaluate n g z := by
  let S := (range (n-i+1)).image (fun j => i+j)
  have hs : S ⊆ range (n+1) := by
    intro t hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    rw [mem_range] at hj ⊢
    omega
  calc
    _ = ∑ t ∈ S, g ((t:ℤ)-i) * z^t := by
      symm
      apply sum_subset hs
      intro t hm hx
      rw [mem_range] at hm
      have hu : g ((t:ℤ)-i) = 0 := by
        by_contra he
        have := (hg _ he).1
        exact hx (mem_image.mpr ⟨t-i,mem_range.mpr (by omega),by omega⟩)
      rw [hu,zero_mul]
    _ = z^i * ∑ j ∈ range (n-i+1), g j * z^j := by
      unfold S
      rw [sum_image,mul_sum]
      · apply sum_congr rfl
        intro j _
        rw [Nat.cast_add,add_sub_cancel_left,pow_add]
        ring
      intro j _ k _ hh
      exact Nat.add_left_cancel hh
    _ = _ := by
      unfold evaluate
      apply congrArg (fun v => z^i * v)
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      rw [mem_range] at hj
      have hu : g j=0 := by
        by_contra he
        have := ht j he
        omega
      rw [hu,zero_mul]

theorem multiply (hf : Supported f n) (hg : Supported g n)
    (ht : ∀ i j, f i ≠ 0 → g j ≠ 0 → i+j ≤ n) (z : ℝ) :
    evaluate n f z * evaluate n g z =
      evaluate n (fun t => convolve t f g) z := by
  symm
  rw [evaluate,evaluate]
  simp only [extend_sum hf hg,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  rw [mem_range] at hi
  by_cases hu : f i=0
  · simp [hu]
  have he := shifted_sum hg (show i ≤ n by omega) (fun j hj => ht i j hu hj) z
  rw [mul_assoc,← he,mul_sum]
  refine sum_congr rfl ?_
  intro t _
  rw [mul_assoc]

end Patterns.Weighted.DimerSign
