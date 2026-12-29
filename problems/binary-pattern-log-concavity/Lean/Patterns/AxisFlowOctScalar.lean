import Patterns.AxisFlowOctSigns

/-!
# Reassemble the three length ranges

All lengths from the first coefficient onwards are included.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace EightNine

theorem scalar (hx : 5 ≤ X) (hy : 0 ≤ Y) : check X Y := by
  rcases le_or_gt (4*Y) (3*(X-5)) with h|h
  · have he := short (show 0 ≤ X-5-4*(Y/3) by linarith) (show 0 ≤ Y/3 by positivity)
    rw [show 5+(X-5-4*(Y/3))+4*(Y/3)=X by ring,show 3*(Y/3)=Y by ring] at he
    exact he
  rcases le_or_gt Y (X-5) with hh|hh
  · have he := middle (show 0 ≤ X-5-Y by linarith) (show 0 ≤ 4*Y-3*(X-5) by linarith)
    rw [show 5+4*(X-5-Y)+(4*Y-3*(X-5))=X by ring,
        show 3*(X-5-Y)+(4*Y-3*(X-5))=Y by ring] at he
    exact he
  have he := long (sub_nonneg.mpr hx) (sub_nonneg.mpr hh.le)
  rw [show 5+(X-5)=X by ring,show X-5+(Y-(X-5))=Y by ring] at he
  exact he

end EightNine

end Patterns.Weighted.AxisFlow
