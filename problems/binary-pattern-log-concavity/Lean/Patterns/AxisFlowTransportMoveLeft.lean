import Patterns.AxisFlowTransportMoveEarly

/-!
# The left factor at the first two lengths

Keep the backward placement count and apply the sharper
binomial estimates with slope four fifths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem move_left (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 4 ≤ s) (hi : 1 ≤ i) (hr : 2*i+1 ≤ r)
    (ht : t ≤ 1) (hn : n+2 = sliceStart p s r i a+t) :
    (i:ℝ)*(rawSlice p s n r i a).lo*((p-2:ℕ):ℝ)^2 ≤
      (((r-2*i:ℕ):ℝ)+2)*(4/5)*(rawSlice p s n r i a).prev := by
  have h0 : 2 ≤ p := by omega
  rw [raw_lo_at h0 (by omega) hr hn,
    raw_prev_at h0 hi (by omega : 2*i ≤ r+1)
      (by omega : n+(p-2) = sliceStart p s r i a+(p-2-2+t)),
    show r+2-2*i=r-2*i+2 by omega]
  have hl := mul_le_mul_of_nonneg_right (choose_back hi hr)
    (mul_nonneg (sq_nonneg ((p-2:ℕ):ℝ)) (boxes_nn p (s-1) (r-2*i-1) t))
  have hh := mul_le_mul_of_nonneg_left
    (move_edge_boxes hp hu hs (by omega : 1 ≤ r-2*i) ht)
    (Nat.cast_nonneg (α:=ℝ) ((r-i+1).choose (i-1)))
  linarith only [hl,hh]

end Patterns.Weighted.AxisFlow
