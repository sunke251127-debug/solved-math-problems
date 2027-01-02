import Patterns.AxisFlowTransportRateSquare

/-!
# The reverse comparison on common support

For the higher score the rate is in the denominator.
The ordering of the multiplicities again improves the estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.upper_transfer (F : PairFrame p k s r w i j)
    (hr : 2*i ≤ r) (ht : n=sliceStart p s r i a+(t+2)) (hv : n=sliceStart p s w j a+(v+2)) :
    (rawSlice p s n r i a).hi*(rawSlice p s n w j a).mid ≤
      upperFactor (((r-2*i:ℕ):ℝ)+1) (((w-2*j:ℕ):ℝ)+1) ((k:ℝ)+1)*
        ((rawSlice p s n w j a).hi*(rawSlice p s n r i a).mid) := by
  have hp := F.ranges.1
  have hp' : 1 ≤ p := by omega
  have hj := F.lt
  have hh := F.near
  have hh' := F.near'
  have hd := (F.distance a).1
  have hw : 2*j ≤ w := by omega
  have hq : r-2*i ≤ w-2*j := by omega
  have hm : ((r-i:ℕ):ℝ)+1 ≤ ((w-j:ℕ):ℝ)+1 := by
    exact_mod_cast (show r-i+1 ≤ w-j+1 by omega)
  have hx : 0 < ((r-2*i:ℕ):ℝ)+1 := by positivity
  have hy : 0 < ((w-2*j:ℕ):ℝ)+1 := by positivity
  obtain ⟨hs,hu⟩ := F.raw a n
  have ha := score_rate_pos hp' s (r-2*i) t
  have hb := score_rate_pos hp' s (w-2*j) v
  refine transfer_factor (mul_pos hx ha) (mul_pos hy hb) hs.center hu.center
    (raw_hi_rate hp hr ht) (raw_hi_rate hp hw hv)
    (upper_factor_cross hx hy.le (by positivity) hm hb.le ?_)
  rw [add_sub_add_right_eq_sub]
  exact score_rate_square hp' F.free (by omega) hq

end Patterns.Weighted.AxisFlow
