import Patterns.AxisFlowTransportForwardBound

/-!
# The forward excess on the common support

Both central counts and the relevant lower counts are positive.
The two length estimates give one cost for every separation of the hit indices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.forward_distortion (F : PairFrame p k s r w i j)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (ht : n=sliceStart p s r i a+t) (hv : n=sliceStart p s w j a+v) :
    let S := rawSlice p s n r i a
    let T := rawSlice p s n w j a
    (S.lo*T.mid-T.lo*S.mid)^2 ≤
      (((i:ℝ)-j)^2*forwardCost p t)*((S.lo*T.mid)*(T.lo*S.mid)) := by
  obtain ⟨hs,hu⟩ := F.raw a n
  have hp := F.width
  have hk := F.score
  have hx := F.free
  have hh := F.left_le
  have hr := (F.forward_range hl).1
  have hj := F.lt
  have hrw := F.near
  obtain ⟨h1,h2⟩ := F.length_bounds ht hv
  have hV := F.forward_ready hl (by omega)
  have hU := hs.forward_order hu hl hV
  exact (score_rate_distortion (by omega : 1 ≤ p) (by omega : 1 ≤ s-1)
    (by omega : r-2*i-1+2*i ≤ s-1+1) h1 h2 (by omega : r-2*i-1 ≤ w-2*j-1)
    hV hU.le (fun _ => F.lower_transfer hr ht hv)).trans
    (mul_le_mul_of_nonneg_right (F.length_cost ht hv) (mul_nonneg (hV.trans hU).le hV.le))

theorem PairFrame.forward_excess (F : PairFrame p k s r w i j)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    let S := rawSlice p s n r i a
    let T := rawSlice p s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*forwardCost p t)*(S.mid*T.mid) := by
  have hd := (F.distance a).1
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show sliceStart p s w j a ≤ n by omega)
  obtain ⟨hs,hu⟩ := F.raw a n
  have hV := F.forward_ready hl (by omega)
  exact hs.forward_ratio hu (hV.trans (hs.forward_order hu hl hV)) hV
    (F.forward_distortion hl ht hv)

end Patterns.Weighted.AxisFlow
