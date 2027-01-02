import Patterns.AxisFlowPivotSixMean
import Patterns.AxisFlowTransportBinomial

/-!
# Keep the fifth binomial term even at four free slots

The fourth difference is evaluated at length zero in the
remaining convolution. Evaluating that coefficient directly
removes the need for a fifth free slot.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixMoment

theorem terminal (p s q t l : ℕ) :
    hitPile (boxTail p s q t) l 0 = boxes p s q t := by
  simp [hitPile,convolve,boxTail,boxes]

theorem terms (s q t : ℕ) :
    15*boxes 6 (s+4) q t+20*boxes 6 (s+3) q (t+1)+
    15*boxes 6 (s+2) q (t+2)+6*boxes 6 (s+1) q (t+3)+boxes 6 s q (t+4) ≤
      boxes 6 (s+4) (q+2) (t+4) := by
  apply le_trans _ (tail_two (by decide : 4 < 6) _ _ _)
  rw [tail_succ 6 (s+3) q t 1 3,tail_succ 6 (s+2) q (t+1) 2 2,
    tail_succ 6 (s+1) q (t+2) 3 1,tail_succ 6 s q (t+3) 4 0,terminal]
  norm_num [Nat.choose]
  linarith

theorem five_terms (hs : 4 ≤ s) (q t : ℕ) :
    15*boxes 6 s q t+20*boxes 6 (s-1) q (t+1)+
    15*boxes 6 (s-2) q (t+2)+6*boxes 6 (s-3) q (t+3)+boxes 6 (s-4) q (t+4) ≤
      boxes 6 s (q+2) (t+4) := by
  have he := terms (s-4) q t
  rwa [Nat.sub_add_cancel hs,show s-4+3=s-1 by omega,show s-4+2=s-2 by omega,
    show s-4+1=s-3 by omega] at he

end SixMoment

end Patterns.Weighted.AxisFlow
