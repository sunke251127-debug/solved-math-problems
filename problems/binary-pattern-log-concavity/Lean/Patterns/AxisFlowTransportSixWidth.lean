import Patterns.AxisFlowTransportSixPoly

/-!
# Four uniform binomial weights

The constant term takes its smallest normalized value at
eight. The other three minima occur at six.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem six_weights (hp : 6 ≤ p) (hu : p ≤ 8) :
    ((p:ℝ)-2)^2*(7/9) ≤ (p.choose 2:ℝ) ∧
    ((p:ℝ)-2)^2*(5/4) ≤ (p.choose 3:ℝ) ∧
    ((p:ℝ)-2)^2*(15/16) ≤ (p.choose 4:ℝ) ∧
    ((p:ℝ)-2)^2*(3/8) ≤ (p.choose 5:ℝ) := by
  rcases (show p=6 ∨ p=7 ∨ p=8 by omega) with h|h|h <;>
    subst p <;> norm_num [Nat.choose]

theorem six_prefix (hp : 6 ≤ p) (hu : p ≤ 8) (hs : 4 ≤ s) (q t : ℕ) :
    ((p:ℝ)-2)^2*(7/9*boxes p s q t+5/4*boxes p (s-1) q (t+1)+
      15/16*boxes p (s-2) q (t+2)+3/8*boxes p (s-3) q (t+3)) ≤
        boxes p s (q+2) (t+(p-2)) := by
  obtain ⟨hzero,hone,htwo,hthree⟩ := six_weights hp hu
  apply le_trans _ (short_triangle (by omega : 5 ≤ p) hs q t)
  simp only [mul_add,← mul_assoc]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (hzero) (boxes_nn _ _ _ _))
    (mul_le_mul_of_nonneg_right (hone) (boxes_nn _ _ _ _)))
    (mul_le_mul_of_nonneg_right (htwo) (boxes_nn _ _ _ _)))
    (mul_le_mul_of_nonneg_right (hthree) (boxes_nn _ _ _ _))

end Patterns.Weighted.AxisFlow
