import Patterns.AxisFlowDelayCross

/-!
# Reverse product after the displacement

The bound holds for every width from five onward.
It depends only on the numbers of ordinary slots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

theorem product (F : PairFrame p k s r w i j) (hp : 5 ≤ p) (hr : 2*i ≤ r)
    (ht : n=sliceStart p s r i a+(t+2)) (hv : n=sliceStart p s w j a+v) :
    let S := raisedRaw p s n r i a
    let T := raisedRaw p s n w j a
    S.hi*T.lo ≤ upperFactor (((r-2*i:ℕ):ℝ)+1) (shiftTop (r-2*i) (w-2*j):ℝ)
      (8*((k:ℝ)+1))*(S.mid*T.mid) := by
  have hp' : 1 ≤ p := by omega
  have hk := F.score
  have hs := F.free
  have hj := F.lt
  have hw := F.near
  have hw' := F.near'
  have hu : 2*j+1 ≤ w := by omega
  have hn : 0 < ((w-j:ℕ):ℝ) := by exact_mod_cast (show 0 < w-j by omega)
  have hx : 0 < ((r-2*i:ℕ):ℝ)+1 := by positivity
  obtain ⟨hS,hT⟩ := F.raised a n
  refine product_factor (mul_pos hx (score_rate_pos hp' s (r-2*i) t)) hn hS.center hT.center
    (raw_hi_rate (by omega) hr ht) (raised_lo_rate (by omega) (by omega) hu hv) ?_
  have hh : w-2*j ≤ s+1 := by have := F.right_le; omega
  have hm : r-i+1 ≤ k+1 := by have := F.left_le; omega
  have hq : w-2*j ≤ r-2*i+1+2*(i-j) := by omega
  refine SlotDelay.cross hx (by positivity) hn.le (by positivity) ?_ (by positivity) ?_
    (F.shift_scale hr) ?_ ?_ ?_
    (SlotDelay.rate hp hk hs (F.reverse_slots ht hv) hh) (score_rate_pos hp' _ _ _).le
  · exact_mod_cast (show w-2*j ≤ shiftTop (r-2*i) (w-2*j) from le_max_right _ _)
  · exact_mod_cast hm
  · rcases slots F hr with h|h
    · left
      exact_mod_cast h
    right
    exact_mod_cast h
  · positivity
  · exact_mod_cast four_spare hq

end SlotDelay

end Patterns.Weighted.AxisFlow
