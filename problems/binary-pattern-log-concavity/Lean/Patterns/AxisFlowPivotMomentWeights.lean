import Patterns.AxisFlowPivotMomentLast
import Patterns.AxisFlowTransportMomentWidth

/-!
# Weights of the first four summands

Normalize the binomial coefficients by the square of p−2.
These lower bounds work uniformly from width eighteen.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideMoment

theorem weight_zero (hp : 18 ≤ p) :
    ((p:ℝ)-2)^2*(1/2) ≤ (p.choose 2:ℝ) := by
  apply le_trans _ (four_factor_zero (by omega : 1 ≤ p))
  linarith only [show (18:ℝ) ≤ p by exact_mod_cast hp]

theorem weight_one (hp : 18 ≤ p) :
    ((p:ℝ)-2)^2*(51/16) ≤ (p.choose 3:ℝ) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [hit_cubic,← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem weight_two (hp : 18 ≤ p) :
    ((p:ℝ)-2)^2*(191/16) ≤ (p.choose 4:ℝ) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [hit_quartic,← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem weight_three (hp : 18 ≤ p) :
    ((p:ℝ)-2)^2*(267/8) ≤ (p.choose 5:ℝ) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [hit_quintic,← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem four_terms (hp : 18 ≤ p) (hs : 4 ≤ s) (q t : ℕ) :
    ((p:ℝ)-2)^2*(1/2*boxes p s q t+51/16*boxes p (s-1) q (t+1)+
      191/16*boxes p (s-2) q (t+2)+267/8*boxes p (s-3) q (t+3)) ≤
        boxes p s (q+2) (t+(p-2)) := by
  apply le_trans _ (short_triangle (by omega : 5 ≤ p) hs q t)
  simp only [mul_add,← mul_assoc]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (weight_zero hp) (boxes_nn _ _ _ _))
    (mul_le_mul_of_nonneg_right (weight_one hp) (boxes_nn _ _ _ _)))
    (mul_le_mul_of_nonneg_right (weight_two hp) (boxes_nn _ _ _ _)))
    (mul_le_mul_of_nonneg_right (weight_three hp) (boxes_nn _ _ _ _))

end WideMoment

end Patterns.Weighted.AxisFlow
