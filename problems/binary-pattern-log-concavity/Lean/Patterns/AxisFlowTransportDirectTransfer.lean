import Patterns.AxisFlowTransportDirectRange

/-!
# The lower entry against the opposite upper entry

Separate the binomial factors from the two score rates. The
binomial part can only reduce the relative size of the product.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.direct_transfer (F : PairFrame p k s r w i j)
    (hr : 2*i+1 ≤ r) (ht : n=sliceStart p s r i a+t) (hv : n=sliceStart p s w j a+(v+2))
    (hh : scoreRate p (s-1) (r-2*i-1) t ≤ y*scoreRate p s (w-2*j) v) :
    (rawSlice p s n r i a).lo*(rawSlice p s n w j a).hi ≤
      y*((rawSlice p s n r i a).mid*(rawSlice p s n w j a).mid) := by
  obtain ⟨hp,hs,_⟩ := F.ranges
  have hp' : 1 ≤ p := by omega
  have hj := F.lt
  have hw := F.near
  have hu : 2*j ≤ w := by omega
  have hm : 0 < ((r-i:ℕ):ℝ) := by exact_mod_cast (show 0 < r-i by omega)
  have hx : 0 < ((w-2*j:ℕ):ℝ)+1 := by positivity
  obtain ⟨hS,hT⟩ := F.raw a n
  refine product_factor hm (mul_pos hx (score_rate_pos hp' s (w-2*j) v)) hS.center hT.center
    (raw_lo_rate hp hs hr ht) (raw_hi_rate hp hu hv) ?_
  have he := mul_le_mul (F.direct_fraction (by omega)) hh
    (score_rate_pos hp' (s-1) (r-2*i-1) t).le (mul_pos hm hx).le
  linarith only [he]

theorem PairFrame.direct_middle (F : PairFrame p k s r w i j)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    0 < (rawSlice p s n r i a).mid*(rawSlice p s n w j a).mid := by
  have hr := (F.forward_range hl).1
  refine mul_pos ?_ (F.active (Or.inl hl)).2
  rw [raw_mid F.ranges.1]
  omega

end Patterns.Weighted.AxisFlow
