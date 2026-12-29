import Patterns.AxisFlowTransportTradeCompare

/-!
# The lower factor at width nine

One extra hit contributes two bounded parts up to a possible
boundary loss of one. This compensates for the extra delay.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem nine_line_pos (hx : 5 ≤ X) (hy : Y ≤ 39) : 0 < nineLine X Y := by
  unfold nineLine
  linarith only [hx,hy]

theorem nine_line_lower (hr : q+1 ≤ s) (hd : 1 ≤ d) (ht : t ≤ 9*d+2)
    (hu : q+2*d ≤ u+1) (hv : v+1 ≤ t+7*d) :
    nineLine ((s:ℝ)+q) t ≤ (s:ℝ)+1+15/16*u-9/64*((v:ℝ)+1) := by
  unfold nineLine
  linarith only [show (q:ℝ)+1 ≤ s by exact_mod_cast hr,
    show (1:ℝ) ≤ d by exact_mod_cast hd,
    show (t:ℝ) ≤ 9*d+2 by exact_mod_cast ht,
    show (q:ℝ)+2*d ≤ u+1 by exact_mod_cast hu,
    show (v:ℝ)+1 ≤ (t:ℝ)+7*d by exact_mod_cast hv]

theorem nine_right (hr : q+1 ≤ s) (hd : 1 ≤ d) (ht : t ≤ 9*d+2)
    (hu : q+2*d ≤ u+1) (hw : u ≤ s+1) (hv : v+1 ≤ t+7*d)
    (hl : 0 < nineLine ((s:ℝ)+q) t) :
    nineLine ((s:ℝ)+q) t*(nineLine ((s:ℝ)+q) t+1) ≤
      ((v:ℝ)+1)*(v+2)*scoreRate 9 s u v := by
  refine score_rate_trade (by decide) (by omega) (by norm_num : (0:ℝ) ≤ 9/64) ?_ hl
    (nine_line_lower hr hd ht hu hv)
  push_cast
  linarith only [show (u:ℝ) ≤ (s:ℝ)+1 by exact_mod_cast hw]

end Patterns.Weighted.AxisFlow
