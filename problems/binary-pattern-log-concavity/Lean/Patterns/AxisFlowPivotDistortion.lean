import Patterns.AxisFlowPivotIterate
import Patterns.AxisFlowTransportMoveSquare

/-!
# Exact distortion bound in the forward direction

The square of the difference of the hit counts is separated
from a cost depending only on the width and the lower length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.raised_move_excess (F : PairFrame p k s r w i j) (hp : 5 ≤ p)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    let S := raisedRaw p s n r i a
    let T := raisedRaw p s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*moveCost t ((p:ℝ)-2))*(S.mid*T.mid) := by
  obtain ⟨hr,_,_,hh⟩ := F.raised_forward_range hl
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hh
  have hv' : n=sliceStart p s w j a+(v+2) := by omega
  have he := (F.direct_range hp ht hv').2.1
  have hj := F.lt
  have hk := F.free
  have hb := F.left_le
  have hw := F.near
  have h₁ : r-2*i-1+2*(i-j) ≤ s := by omega
  have h₂ : r-2*i-1+2*(i-j) ≤ w-2*j := by omega
  have h₃ : v ≤ t+(p-2)*(i-j) := by omega
  obtain ⟨hS,hT⟩ := F.raised a n
  dsimp only
  rw [← Nat.cast_sub hj.le]
  exact hS.direct_lower hT (F.raised_middle hl ht) hl
    (F.raised_transfer hr ht hv' (WindowSlope.factor hp (F.score.trans hk) h₁ h₂ h₃))
    (move_square (by omega) (by omega) t)

end Patterns.Weighted.AxisFlow
