import Patterns.AxisFlowPivotSixRatio

/-!
# Retain the forward placement ratio

The factor from choosing the marked positions is bounded by
q divided by q plus the difference of the hit counts. Keep
this ratio through the comparison of the two rows.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.placement (F : PairFrame p k s r w i j) (hr : 2*i+1 ≤ r) :
    ((r-2*i:ℕ):ℝ)*(((w-j:ℕ):ℝ)+1) ≤
    (((r-2*i:ℕ):ℝ)/(((r-2*i:ℕ):ℝ)+((i-j:ℕ):ℝ)))*
      (((r-i:ℕ):ℝ)*(((w-2*j:ℕ):ℝ)+1)) := by
  have hj := F.lt
  have hw := F.near
  have hu : ((r-2*i:ℕ):ℝ)+((i-j:ℕ):ℝ) ≤ ((w-2*j:ℕ):ℝ)+1 := by
    exact_mod_cast (show r-2*i+(i-j) ≤ w-2*j+1 by omega)
  have hx : 0 < r-2*i := by omega
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    show ((w-j:ℕ):ℝ)=((w-2*j:ℕ):ℝ)+j by exact_mod_cast (show w-j=w-2*j+j by omega),
    show ((r-i:ℕ):ℝ)=((r-2*i:ℕ):ℝ)+((i-j:ℕ):ℝ)+j by
      exact_mod_cast (show r-i=r-2*i+(i-j)+j by omega)]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ ((r-2*i:ℕ):ℝ)*j by positivity)]

theorem PairFrame.placed_transfer (F : PairFrame p k s r w i j)
    (hr : 2*i+1 ≤ r) (ht : n=sliceStart p s r i a+t) (hv : n=sliceStart p s w j a+(v+2))
    (hh : scoreRate p s (r-2*i-1) t ≤ y*scoreRate p s (w-2*j) v) :
    (raisedRaw p s n r i a).lo*(raisedRaw p s n w j a).hi ≤
      (((r-2*i:ℕ):ℝ)/(((r-2*i:ℕ):ℝ)+((i-j:ℕ):ℝ))*y)*
        ((raisedRaw p s n r i a).mid*(raisedRaw p s n w j a).mid) := by
  obtain ⟨hp,hs,_⟩ := F.ranges
  have hp' : 1 ≤ p := by omega
  have hj := F.lt
  have hw := F.near
  have hb := F.left_le
  have hk := F.free
  have hu : 2*j ≤ w := by omega
  have hm : 0 < ((r-i:ℕ):ℝ) := by exact_mod_cast (show 0 < r-i by omega)
  have hx : 0 < ((w-2*j:ℕ):ℝ)+1 := by positivity
  obtain ⟨hS,hT⟩ := F.raised a n
  refine product_factor hm (mul_pos hx (score_rate_pos hp' s (w-2*j) v)) hS.center hT.center
    (raised_lo_rate hp hs hr ht) (raw_hi_rate hp hu hv) ?_
  have hy := (score_lift_rate hp' hs (by omega : r-2*i-1 ≤ s) t).trans hh
  have he := mul_le_mul (F.placement hr) hy
    (mul_pos (score_lift_pos hs) (score_rate_pos hp' _ _ _)).le (by positivity)
  linarith only [he]

end Patterns.Weighted.AxisFlow
