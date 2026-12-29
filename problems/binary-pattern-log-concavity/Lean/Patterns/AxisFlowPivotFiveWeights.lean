import Patterns.AxisFlowPivotFiveMean

/-!
# The four binomial contributions at width five

Keep the first four coefficients after adding two gates and moving
the free parts one at a time. Each omitted contribution is nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace FiveMoment

theorem terms (s q t : ℕ) :
    10*boxes 5 (s+3) q t+10*boxes 5 (s+2) q (t+1)+
    5*boxes 5 (s+1) q (t+2)+boxes 5 s q (t+3) ≤
      boxes 5 (s+3) (q+2) (t+3) := by
  apply le_trans _ (tail_two (by decide : 3 < 5) _ _ _)
  rw [tail_succ 5 (s+2) q t 1 2,tail_succ 5 (s+1) q (t+1) 2 1,
    tail_succ 5 s q (t+2) 3 0,SixMoment.terminal]
  norm_num [Nat.choose]
  linarith

theorem four_terms (hs : 3 ≤ s) (q t : ℕ) :
    10*boxes 5 s q t+10*boxes 5 (s-1) q (t+1)+
    5*boxes 5 (s-2) q (t+2)+boxes 5 (s-3) q (t+3) ≤
      boxes 5 s (q+2) (t+3) := by
  have he := terms (s-3) q t
  rwa [Nat.sub_add_cancel hs,show s-3+2=s-1 by omega,show s-3+1=s-2 by omega] at he

end FiveMoment

end Patterns.Weighted.AxisFlow
