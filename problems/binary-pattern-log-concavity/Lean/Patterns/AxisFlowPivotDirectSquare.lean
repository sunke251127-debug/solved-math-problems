import Patterns.AxisFlowPivotDirect
import Patterns.AxisFlowTransportDirectSquare

/-!
# An excess bound on the shorter offset

At fixed times t and v compare the full lower–upper product
with the middle product. Their offsets differ by two fewer
steps than the offsets of two lower entries.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.raised_direct_distortion (F : PairFrame p k s r w i j) (hp : 5 ≤ p)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+t) (hv : n=sliceStart p s w j a+(v+2)) :
    let S := raisedRaw p s n r i a
    let T := raisedRaw p s n w j a
    S.excess T ≤ 16*(((v:ℝ)-t)/(t+1:ℝ))^2*(S.mid*T.mid) := by
  obtain ⟨hs,hu⟩ := F.raised a n
  have hk := F.score
  have hx := F.free
  have hh := F.left_le
  have hr := (F.raised_forward_range hl).1
  have hj := F.lt
  have hw := F.near
  have hp' : 1 ≤ p := by omega
  obtain ⟨h1,_,h2⟩ := F.direct_range hp ht hv
  have hV := F.raised_middle hl ht
  have hU := hl
  unfold ScoreSlice.forward at hU
  unfold ScoreSlice.excess
  refine excess_ratio (hV.trans hU) hV hV.le (le_of_eq (mul_comm _ _)) ?_ ?_
  · rw [mul_comm ((raisedRaw p s n r i a).hi*(raisedRaw p s n w j a).lo)]
    exact hs.product_bound hu
  refine score_rate_distortion hp' (by omega : 1 ≤ s)
    (by omega : r-2*i-1+2*i ≤ s+1) h1 h2 (by omega : r-2*i-1 ≤ w-2*j)
    hV hU.le ?_
  exact fun _ _ he => F.raised_transfer hr ht hv he

end Patterns.Weighted.AxisFlow
