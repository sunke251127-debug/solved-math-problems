import ForestOrder

/-! Completion of the component estimate for arbitrarily many ordered rows.
The counts c_i record which endpoint is charged on each edge of a tree. -/
namespace Screening.Forest
open Finset

noncomputable def slope (n i : ℕ) : ℝ := (i:ℝ)-((n:ℝ)-1)/2

theorem slope_bound {n i : ℕ} (hi : i ∈ range n) :
    2*|slope n i| ≤ (n:ℝ)-1 := by
  have he : (i:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (show i+1 ≤ n from mem_range.mp hi)
  have hn : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
  unfold slope
  have a : |(i:ℝ)-((n:ℝ)-1)/2| ≤ ((n:ℝ)-1)/2 :=
    abs_le.mpr ⟨by linarith only [hn],by linarith only [he]⟩
  linarith only [a]

theorem tree_order (n : ℕ) (y c : ℕ → ℝ)
    (h : ∀ i < n, ∀ j < i, y j ≤ y i)
    (hc : ∀ i ∈ range n, 0 ≤ c i ∧ c i ≤ (n:ℝ)-1)
    (total : (∑ i ∈ range n, c i) = (n:ℝ)-1) :
    (∑ i ∈ range n, ∑ j ∈ range i, |y i-y j|/2)
      + (∑ i ∈ range n, (c i*|y i|-3*y i^2/4)) ≤
    (n:ℝ)*((n:ℝ)^2-1)/36+2*((n:ℝ)-1)^2/3
      - (∑ i ∈ range n, 3*(error (y i) (slope n i) (c i))^2/4) := by
  rw [sorted_linear n y h,← sum_add_distrib]
  have key : (∑ i ∈ range n, (slope n i)^2) = (n:ℝ)*((n:ℝ)^2-1)/12 := by
    unfold slope
    rw [centered_energy]
    ring
  calc
    _ ≤ ∑ i ∈ range n, ((slope n i)^2*(1/3)+2*((n:ℝ)-1)/3*c i
            -3*(error (y i) (slope n i) (c i))^2/4) := by
      refine sum_le_sum fun i hi => ?_
      have a := order_square (y i) (slope n i) (c i)
      have b := concentration (slope_bound hi) (hc i hi).1 (hc i hi).2
      unfold slope at *
      linarith only [a,b]
    _ = _ := by
      rw [sum_sub_distrib,sum_add_distrib,← sum_mul,key,← mul_sum,total]
      ring

end Screening.Forest
