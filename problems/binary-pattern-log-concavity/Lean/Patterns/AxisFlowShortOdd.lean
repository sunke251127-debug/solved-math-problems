import Patterns.SlopeLoss
import Patterns.AxisWords

/-!
# An affine upper bound for the retained odd reference

The error estimate for the odd loss costs at most
one product of the two indices. The coefficient
of the activity is exactly four after clearing j+2.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {P K k j p : ℕ} {x y z A B : ℝ} {c : Center}

theorem odd_upper (ho : j%2=1) (hj : j ≤ k+1) (hx : 0 ≤ x) :
    ((j:ℝ)+2)*oddGap j x ≤ ((k:ℝ)+1)*(j+2)-4*x := by
  have hk : (j:ℝ) ≤ k+1 := by exact_mod_cast hj
  obtain ⟨m,rfl⟩ : ∃ m, j=2*m+1 := ⟨j/2,by omega⟩
  have he := Slope.error_le hx m
  unfold Slope.error at he
  have hf : (((2*m+1:ℕ):ℝ)+2)*oddGap (2*m+1) x =
      2*(m:ℝ)+2 - 4*((m:ℝ)+1)^2*loss (2*m+1) x := by
    unfold oddGap scale
    push_cast
    field_simp
    <;> ring
  rw [hf]
  push_cast at hk ⊢
  have ht := mul_le_mul_of_nonneg_right hk (show 0 ≤ 2*(m:ℝ)+1+2 by positivity)
  linarith only [he,ht,sq_nonneg (m:ℝ),Nat.cast_nonneg (α:=ℝ) m]

theorem odd_room (hk : 278 ≤ k) (hj : j ≤ k+1) :
    ((k:ℝ)+1)*(j+2) ≤ 51/50*(k:ℝ)^2 := by
  have h₁ : (278:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (j:ℝ) ≤ k+1 := by exact_mod_cast hj
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (k:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) k),h₁]

theorem odd_beyond (hk : 278 ≤ k) (ho : j%2=1) (hj : j ≤ k+1)
    (hx : 85*((k:ℝ)+1)*(j+2) ≤ x) :
    oddGap j x < ((k:ℝ)+1)*(1-(174+19/10*(x/(k:ℝ)^2))) := by
  have hp : 0 < k := by omega
  have ht : 0 < ((k:ℝ)+1)*(j+2) := by positivity
  have h₁ : 0 ≤ x := by linarith only [ht,hx]
  have h₂ := mul_le_mul_of_nonneg_right (odd_room hk hj)
    (show 0 ≤ x/(k:ℝ)^2 by positivity)
  have h₃ : (k:ℝ)^2*(x/(k:ℝ)^2)=x := by field_simp
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ (j:ℝ)+2 by positivity)
  linarith only [odd_upper ho hj h₁,hx,h₂,h₃,ht]

end Patterns.Weighted.AxisFlow
