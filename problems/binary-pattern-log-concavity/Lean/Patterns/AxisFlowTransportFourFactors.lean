import Patterns.AxisFlowTransportTerm

/-!
# Numerical coefficients at width fifteen

Translate both parameters by their lower endpoints. After clearing
the fixed denominators all coefficients in the differences are nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem hit_quartic (n : ℕ) :
    (n.choose 4:ℝ) = (n:ℝ)*(n-1:ℝ)*(n-2:ℝ)*(n-3:ℝ)/24 := by
  rw [hit_choose_step n 3,hit_cubic]
  push_cast
  ring

theorem four_factor_zero (hp : 1 ≤ p) :
    ((p:ℝ)-1)^2*(1/2) ≤ (p.choose 2:ℝ) := by
  rw [hit_choose_step p 1,Nat.choose_one_right]
  push_cast
  linarith only [show (1:ℝ) ≤ p by exact_mod_cast hp]

theorem four_factor_one (hp : 15 ≤ p) (hs : 16 ≤ s) :
    ((p:ℝ)-1)^2*(31/200*boxScale p s) ≤ (p.choose 3:ℝ)*s := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [boxScale,hit_cubic,← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem four_factor_two (hp : 15 ≤ p) (hs : 16 ≤ s) :
    ((p:ℝ)-1)^2*(29/1000*boxScale p s^2) ≤ (p.choose 4:ℝ)*((s:ℝ)*(s-1:ℝ)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [boxScale,hit_quartic,← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem four_factor_three (hp : 15 ≤ p) (hs : 16 ≤ s) :
    ((p:ℝ)-1)^2*(19/5000*boxScale p s^3) ≤ (p.choose 5:ℝ)*((s:ℝ)*(s-1:ℝ)*(s-2:ℝ)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [boxScale,hit_quintic,← sub_nonneg]
  push_cast
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
