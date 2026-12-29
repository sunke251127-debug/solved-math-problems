import Patterns.AxisFlowBiFour

/-!
# Four terms starting at score four

Stop the successive prefix expansions one step earlier. Four
unrestricted coordinates suffice, and the final binomial coefficient
already has lower index five.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem triangle_four (p s q t d : ℕ) :
    ((d+5).choose 2:ℝ)*boxes p (s+4) q t+
    ((d+5).choose 3:ℝ)*boxes p (s+3) q (t+1)+
    ((d+5).choose 4:ℝ)*boxes p (s+2) q (t+2)+
    ((d+5).choose 5:ℝ)*boxes p (s+1) q (t+3) ≤
      hitPile (boxTail p (s+4) q t) 1 (d+3) := by
  rw [tail_succ p (s+3) q t 1 (d+2),tail_succ p (s+2) q (t+1) 2 (d+1),
    tail_succ p (s+1) q (t+2) 3 d,
    show 1+1+(d+3)=d+5 by omega,show 2+1+(d+2)=d+5 by omega,
    show 3+1+(d+1)=d+5 by omega]
  have hh := triangle_low p s q (t+3) 4 d
  rw [show 4+1+d=d+5 by omega] at hh
  linarith! only [hh]

theorem short_triangle (hp : 5 ≤ p) (hs : 4 ≤ s) (q t : ℕ) :
    (p.choose 2:ℝ)*boxes p s q t+
    (p.choose 3:ℝ)*boxes p (s-1) q (t+1)+
    (p.choose 4:ℝ)*boxes p (s-2) q (t+2)+
    (p.choose 5:ℝ)*boxes p (s-3) q (t+3) ≤
      boxes p s (q+2) (t+(p-2)) := by
  have he := triangle_four p (s-4) q t (p-5)
  rw [Nat.sub_add_cancel hp,Nat.sub_add_cancel hs,show s-4+3=s-1 by omega,
    show s-4+2=s-2 by omega,show s-4+1=s-3 by omega,show p-5+3=p-2 by omega] at he
  exact he.trans (tail_two (by omega) _ _ _)

end Patterns.Weighted.AxisFlow
