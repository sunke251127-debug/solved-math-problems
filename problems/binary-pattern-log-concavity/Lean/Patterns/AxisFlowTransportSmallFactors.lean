import Patterns.AxisFlowTransportSmallTriangle

/-!
# Width dominates the loss at the initial scores

Normalize the four binomials by the same width and score scale.
The last three coefficients have uniform lower bounds from width
twenty-four onwards.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem small_factor_one (hp : 24 ≤ p) (hs : 4 ≤ s) :
    ((p:ℝ)-1)^2*(13/100*boxScale p s) ≤ (p.choose 3:ℝ)*s := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [boxScale,hit_cubic,← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem small_factor_two (hp : 24 ≤ p) (hs : 4 ≤ s) :
    ((p:ℝ)-1)^2*(9/500*boxScale p s^2) ≤ (p.choose 4:ℝ)*((s:ℝ)*(s-1:ℝ)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [boxScale,hit_quartic,← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem small_factor_three (hp : 24 ≤ p) (hs : 4 ≤ s) :
    ((p:ℝ)-1)^2*(1/800*boxScale p s^3) ≤ (p.choose 5:ℝ)*((s:ℝ)*(s-1:ℝ)*(s-2:ℝ)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [boxScale,hit_quintic,← sub_nonneg]
  push_cast
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
