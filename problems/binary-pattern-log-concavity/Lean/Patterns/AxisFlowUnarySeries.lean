import Patterns.AxisFlowUnaryRatio

/-!
# Charging the entire tail to its first term

The sum may end before the first feasible count.
This form also covers the optional row when an
extra dimer would no longer fit.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {s r j i a b n k m d l : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem unary_finite (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hd : ∀ i < d, f i=0)
    (hu : ∀ i, d ≤ i → f (i+1) ≤ (1/5500)*f i) (m : ℕ) :
    (1-1/5500)*(∑ i ∈ range (m+1), f i) ≤ f d := by
  rcases lt_or_ge m d with hm|hm
  · have hh : ∑ i ∈ range (m+1), f i = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      exact hd i (by omega)
    rw [hh,mul_zero]
    exact hf d
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  have h₀ : ∑ i ∈ range d, f i = 0 := sum_eq_zero fun i hi => hd i (mem_range.mp hi)
  rw [Nat.add_assoc,sum_range_add,h₀,zero_add]
  have hh := sum_le_sum (s:=range l) fun i _ => hu (d+i) (by omega)
  rw [← mul_sum] at hh
  have he : (∑ i ∈ range (l+1), f (d+i)) =
      (∑ i ∈ range l, f (d+i+1))+f d := by
    rw [sum_range_succ']
    simp only [Nat.add_assoc,Nat.add_zero]
  rw [sum_range_succ] at he ⊢
  linarith only [hh,he,hf (d+l)]

theorem unary_sum_upper (hk : 1000000000000000000 ≤ k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hs : s ≤ k+2) (hr : k-2 ≤ r)
    (hd : r ≤ 2*d+6006) (hn : n+d=a+s+r) (m : ℕ) :
    (1-1/5500)*unarySum s n r a m z ≤ unaryLead z r d := by
  rw [← unary_start hn]
  apply unary_finite _ (unary_nonneg hz _ _ _ _)
  · intro i hi
    rw [unaryPart,unary_before (by omega : n+i < a+s+r),mul_zero]
  exact fun i hi => unary_ratio hk hz ht hs hr hd hn hi

theorem unary_sum_lower (hz : 0 ≤ z) (hn : n+d=a+s+r) (hm : d ≤ m) :
    unaryLead z r d ≤ unarySum s n r a m z := by
  rw [← unary_start hn]
  exact single_le_sum (s:=range (m+1)) (f:=unaryPart s n r a z)
    (fun i _ => unary_nonneg hz _ _ _ _ i) (mem_range.mpr (by omega))

end Patterns.Weighted.AxisFlow
