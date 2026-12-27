import Patterns.AxisFlowKernelInterior

/-!
# A full single-step sum dominates its binomial midpoint

The compensation condition depends only on the original
length, order and width. Any extra offset is allowed,
including one beyond the whole support.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p n i j a b c s d u v h l t : ℕ}

theorem base_payment (m : Model Z) (hp : 4 ≤ p) (hs : Compensated p n (s+2))
    (a : ℕ) :
    (p:ℝ)*tier m p n 0 a (s+1) ≤
    (p:ℝ)*(p-1)*(p-3)/12*tier m p n 0 (a+1) s := by
  have hn : 12*(n:ℝ) ≤ ((s:ℝ)+1)*(p-1)*(p-3) := by
    have h : 12*n ≤ (s+1)*(p-1)*(p-3) := hs
    have h' : ((12*n:ℕ):ℝ) ≤ (((s+1)*(p-1)*(p-3):ℕ):ℝ) := Nat.cast_le.mpr h
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_sub (by omega : 3 ≤ p)] at h'
    push_cast at h'
    exact h'
  have ht := base_nn m p n (a+1) s
  have hu : tier m p n 0 a (s+1)*((s:ℝ)+1) ≤ (n:ℝ)*tier m p n 0 (a+1) s := by
    by_cases ha : a+1 ≤ n
    · exact first_drop m ha p s
    have hx : tier m p n 0 a (s+1) = 0 := by
      simp only [tier,row,shifted]
      split
      · rw [show n-a=0 by omega,Nat.choose_eq_zero_of_lt (by omega : 0 < s+1),Nat.cast_zero]
      · rfl
    rw [hx,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) ht
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hn (mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) ht),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) p)]

theorem base_single (m : Model Z) (hp : 4 ≤ p) (hs : 3 ≤ s)
    (a : ℕ) (hc : Compensated p n s) :
    (p:ℝ)*twin m p n a s p ≤ ∑ t ∈ range p, tier m p n 0 (a+t+1) s := by
  obtain ⟨s,rfl⟩ : ∃ j, s=j+2 := ⟨s-2,by omega⟩
  have he : p/2+(p+1)/2=p := by omega
  have h₁ := base_interior (a:=a) m hp n (by omega : 1 ≤ s) he (by omega) (by omega)
  have h₂ := base_last (a:=a) m n s he (by omega) (by omega)
  have h₃ := base_payment m hp hc (a+p/2+1)
  have h₄ : (∑ t ∈ range p, tier m p n 0 (a+t+1) (s+2)) =
      (∑ t ∈ range (p-1), tier m p n 0 (a+(t+1)) (s+2)) + tier m p n 0 (a+p) (s+2) := by
    have hh := sum_range_succ (fun t => tier m p n 0 (a+(t+1)) (s+2)) (p-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hh
    simpa only [Nat.add_assoc] using hh
  rw [h₄,twin]
  linarith! only [h₁,h₂,h₃]

end Patterns.Weighted.AxisFlow
