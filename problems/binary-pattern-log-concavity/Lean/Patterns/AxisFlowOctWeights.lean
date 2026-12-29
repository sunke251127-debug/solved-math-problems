import Patterns.AxisFlowOctFifth

/-!
# A common list of five weights

Scaling by the squared displacement gives a uniform
lower bound for both widths. Only the first weight is rounded.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace EightNine

theorem triangle (hp : 8 ≤ p) (hs : 4 ≤ s) (q t : ℕ) :
    (p.choose 2:ℝ)*boxes p s q t+(p.choose 3:ℝ)*boxes p (s-1) q (t+1)+
    (p.choose 4:ℝ)*boxes p (s-2) q (t+2)+(p.choose 5:ℝ)*boxes p (s-3) q (t+3)+
    (p.choose 6:ℝ)*boxes p (s-4) q (t+4) ≤ boxes p s (q+2) (t+(p-2)) := by
  have he := five p (s-4) q t (p-6)
  rw [Nat.sub_add_cancel (by omega : 6 ≤ p),Nat.sub_add_cancel hs,show s-4+3=s-1 by omega,
    show s-4+2=s-2 by omega,show s-4+1=s-3 by omega,show p-6+4=p-2 by omega] at he
  exact he.trans (tail_two (by omega) _ _ _)

theorem five_terms (hp : 8 ≤ p) (hu : p ≤ 9) (hs : 4 ≤ s) (q t : ℕ) :
    ((p:ℝ)-2)^2*(132*boxes p s q t+280*boxes p (s-1) q (t+1)+
      350*boxes p (s-2) q (t+2)+280*boxes p (s-3) q (t+3)+140*boxes p (s-4) q (t+4)) ≤
      180*boxes p s (q+2) (t+(p-2)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (triangle hp hs q t) (by norm_num : (0:ℝ) ≤ 180))
  have h₀ := boxes_nn p s q t
  have h₁ := boxes_nn p (s-1) q (t+1)
  have h₂ := boxes_nn p (s-2) q (t+2)
  have h₃ := boxes_nn p (s-3) q (t+3)
  have h₄ := boxes_nn p (s-4) q (t+4)
  interval_cases p <;> norm_num [Nat.choose] <;> linarith

end EightNine

end Patterns.Weighted.AxisFlow
