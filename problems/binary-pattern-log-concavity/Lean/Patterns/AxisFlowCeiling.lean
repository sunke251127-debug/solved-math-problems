import Patterns.LengthSeries

/-!
# An upper growth bound closed under convolution

Multiplying a coefficient by its degree counts all ways
to lower one coordinate, with multiplicity. The resulting
upper parameters add when two groups are combined.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p q s t u v n i j k a b d : ℕ} {f g : Coeffs} {L U : ℝ}

local infixr:67 " ⊛ " => convolve

def Ceiling (L : ℝ) (f : Coeffs) : Prop :=
  ∀ n : ℕ, ((n:ℝ)+1)*f (n+1) ≤ ((n:ℝ)+L)*f n

theorem Ceiling.left (h : Ceiling L f) (hg : ∀ i, 0 ≤ g i) (n : ℕ) :
    (moment f ⊛ g) (n+1) ≤ (moment f ⊛ g) n + L*(f ⊛ g) n := by
  simp only [convolve]
  rw [sum_range_succ',mul_sum,← sum_add_distrib]
  have hh : moment f 0 = 0 := by simp [moment]
  rw [hh,zero_mul,add_zero]
  apply sum_le_sum
  intro i _
  rw [Nat.add_sub_add_right,moment,moment,Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_right (h i) (hg (n-i))]

theorem Ceiling.combine (hf : Ceiling L f) (hg : Ceiling U g)
    (hf' : ∀ i, 0 ≤ f i) (hg' : ∀ i, 0 ≤ g i) :
    Ceiling (L+U) (f ⊛ g) := by
  intro n
  have h₁ := hf.left hg' n
  have h₂ := hg.left hf' n
  rw [Length.comm (moment g) f,Length.comm g f] at h₂
  have h₃ := congrFun (moment_product f g) n
  have h₄ := congrFun (moment_product f g) (n+1)
  simp only [Pi.add_apply] at h₃ h₄
  change (n:ℝ)*(f ⊛ g) n = _ at h₃
  change ((n+1:ℕ):ℝ)*(f ⊛ g) (n+1) = _ at h₄
  rw [Nat.cast_succ] at h₄
  linarith only [h₁,h₂,h₃,h₄]

end Patterns.Weighted.AxisFlow
