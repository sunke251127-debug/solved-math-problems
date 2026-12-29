import Patterns.AxisFlowTransportBinomial

/-!
# A finite lower bound for two additional parts

The five terms are useful in different ranges. Keeping only the
last term still gives a fourth-order bound at small residual lengths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem boxes_five (hp : 6 ≤ p) (hs : 5 ≤ s) (q t : ℕ) :
    (p.choose 2:ℝ)*boxes p s q t+
    (p.choose 3:ℝ)*boxes p (s-1) q (t+1)+
    (p.choose 4:ℝ)*boxes p (s-2) q (t+2)+
    (p.choose 5:ℝ)*boxes p (s-3) q (t+3)+
    (p.choose 6:ℝ)*boxes p (s-4) q (t+4) ≤
      boxes p s (q+2) (t+(p-2)) := by
  have he := triangle_five p (s-5) q t (p-6)
  rw [Nat.sub_add_cancel hp,Nat.sub_add_cancel hs,show s-5+4=s-1 by omega,
    show s-5+3=s-2 by omega,show s-5+2=s-3 by omega,
    show s-5+1=s-4 by omega,show p-6+4=p-2 by omega] at he
  exact he.trans (tail_two (by omega) _ _ _)

theorem boxes_four (hp : 6 ≤ p) (hs : 5 ≤ s) (q t : ℕ) :
    (p.choose 2:ℝ)*boxes p s q t+
    (p.choose 3:ℝ)*boxes p (s-1) q (t+1)+
    (p.choose 4:ℝ)*boxes p (s-2) q (t+2)+
    (p.choose 5:ℝ)*boxes p (s-3) q (t+3) ≤
      boxes p s (q+2) (t+(p-2)) :=
  (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (boxes_nn _ _ _ _))).trans
    (boxes_five hp hs q t)

theorem boxes_fifth (hp : 6 ≤ p) (hs : 5 ≤ s) (q t : ℕ) :
    (p.choose 6:ℝ)*boxes p (s-4) q (t+4) ≤ boxes p s (q+2) (t+(p-2)) := by
  apply le_trans _ (boxes_five hp hs q t)
  apply le_add_of_nonneg_left
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (boxes_nn _ _ _ _))
    (mul_nonneg (Nat.cast_nonneg _) (boxes_nn _ _ _ _)))
    (mul_nonneg (Nat.cast_nonneg _) (boxes_nn _ _ _ _)))
    (mul_nonneg (Nat.cast_nonneg _) (boxes_nn _ _ _ _))

end Patterns.Weighted.AxisFlow
