import Patterns.AxisFlowSixSpreadRatio

/-!
# From the two gates to the forward cross term

The placement factor cancels the remaining factor in the comparison of rates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

theorem cross (F : PairFrame 6 k s r w i j) (early : Bool)
    (hr : 2*i+1 ≤ r) (ht : n=sliceStart 6 s r i a+t)
    (hv : n=sliceStart 6 s w j a+(v+2)) (he : early → t+4*(i-j) ≤ s+(r-2*i)) :
    let S := raisedRaw 6 s n r i a
    let T := raisedRaw 6 s n w j a
    S.lo*T.hi ≤ SixCheck.factor early s (r-2*i:ℕ) (i-j:ℕ) t*(S.mid*T.mid) := by
  have hj := F.lt
  have hk := F.free
  have hb := F.left_le
  have hw := F.near
  have hq : r-2*i-1+2*(i-j) ≤ s := by omega
  have hu : r-2*i-1+2*(i-j) ≤ w-2*j := by omega
  have hx : v+1 ≤ t+4*(i-j) := by unfold sliceStart at ht hv; omega
  have hh := SixWindow.compare_rate early (F.score.trans hk) hq hu hx
    (by intro h; have := he h; omega)
  rw [show ((r-2*i-1:ℕ):ℝ)+1=(r-2*i:ℕ) by exact_mod_cast (show r-2*i-1+1=r-2*i by omega)] at hh
  have hp : 0 < ((r-2*i:ℕ):ℝ) := by exact_mod_cast (show 0 < r-2*i by omega)
  refine (F.placed_transfer hr ht hv hh).trans_eq ?_
  field_simp

end SixSpread

end Patterns.Weighted.AxisFlow
