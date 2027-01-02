import Patterns.AxisFlowTransportDirectTransfer

/-!
# A displacement bound for the forward excess

Removing the upper offset before the rate comparison saves at
least one unit per comparison, even with two different first edges.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.direct_distortion (F : PairFrame p k s r w i j) (hp : 5 ≤ p)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (ht : n=sliceStart p s r i a+t) (hv : n=sliceStart p s w j a+(v+2)) :
    let S := rawSlice p s n r i a
    let T := rawSlice p s n w j a
    S.excess T ≤ 16*(((v:ℝ)-t)/(t+1:ℝ))^2*(S.mid*T.mid) := by
  obtain ⟨hs,hu⟩ := F.raw a n
  have hk := F.score
  have hx := F.free
  have hh := F.left_le
  have hr := (F.forward_range hl).1
  have hj := F.lt
  have hw := F.near
  have hp' : 1 ≤ p := by omega
  obtain ⟨h1,_,h2⟩ := F.direct_range hp ht hv
  have hV := F.direct_middle hl ht
  have hU := hl
  unfold ScoreSlice.forward at hU
  unfold ScoreSlice.excess
  refine excess_ratio (hV.trans hU) hV hV.le (le_of_eq (mul_comm _ _)) ?_ ?_
  · rw [mul_comm ((rawSlice p s n r i a).hi*(rawSlice p s n w j a).lo)]
    exact hs.product_bound hu
  refine score_rate_distortion hp' (by omega : 1 ≤ s-1)
    (by omega : r-2*i-1+2*i ≤ s-1+1) h1 h2 (by omega : r-2*i-1 ≤ w-2*j+1)
    hV hU.le ?_
  intro y hy he
  have hm := score_rate_free hp' (s-1) (w-2*j) 1 v
  rw [Nat.sub_add_cancel (show 1 ≤ s by omega)] at hm
  exact F.direct_transfer hr ht hv (he.trans (mul_le_mul_of_nonneg_left hm hy))

end Patterns.Weighted.AxisFlow
