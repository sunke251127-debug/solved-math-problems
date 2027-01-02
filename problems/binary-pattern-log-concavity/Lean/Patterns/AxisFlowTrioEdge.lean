import Patterns.AxisFlowTrioCount

/-!
# The forward boundary at slope four over twenty-seven

When the central slice vanishes at the left, the shorter
lengths reduce to a binomial coefficient of order three or four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length SevenMoment

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Trio

theorem edge_boxes (hp : 7 ≤ p) (hs : 4 ≤ s)
    (hq : 1 ≤ q) (ht : t ≤ 1) :
    (q:ℝ)*((p-2:ℕ):ℝ)^2*boxes p (s-1) (q-1) t ≤
      ((q:ℝ)+2)*(4/27)*boxes p s (q+2) (p-2-2+t) := by
  have hh := edge_count (by omega : 5 ≤ p-2)
    (by omega : q+4 ≤ s+q) hq ht
  rw [boxes_near (by omega : t < p),boxes_near (by omega : p-2-2+t < p),
    Nat.choose_symm_add (a:=s-1+(q-1)),Nat.choose_symm_add (a:=s+(q+2)),
    show s-1+(q-1)=s+q-2 by omega,
    show s+(q+2)+(p-2-2+t)=s+q+(p-2)+t by omega]
  exact hh

theorem edge_left (hp : 7 ≤ p) (hs : 4 ≤ s) (hi : 1 ≤ i) (hr : 2*i+1 ≤ r)
    (ht : t ≤ 1) (hn : n+2 = sliceStart p s r i a+t) :
    (i:ℝ)*(rawSlice p s n r i a).lo*((p-2:ℕ):ℝ)^2 ≤
      (((r-2*i:ℕ):ℝ)+2)*(4/27)*(rawSlice p s n r i a).prev := by
  have h0 : 2 ≤ p := by omega
  rw [raw_lo_at h0 (by omega) hr hn,
    raw_prev_at h0 hi (by omega : 2*i ≤ r+1)
      (by omega : n+(p-2) = sliceStart p s r i a+(p-2-2+t)),
    show r+2-2*i=r-2*i+2 by omega]
  have hl := mul_le_mul_of_nonneg_right (choose_back hi hr)
    (mul_nonneg (sq_nonneg ((p-2:ℕ):ℝ)) (boxes_nn p (s-1) (r-2*i-1) t))
  have hh := mul_le_mul_of_nonneg_left
    (edge_boxes hp hs (by omega : 1 ≤ r-2*i) ht)
    (Nat.cast_nonneg (α:=ℝ) ((r-i+1).choose (i-1)))
  linarith only [hl,hh]

theorem forward_edge (F : PairFrame p k s r w i j)
    (hp : 7 ≤ p)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (hn : n < sliceStart p s r i a) :
    ScoreSlice.Pays k i j (4/27) 0 (rawSlice p s n r i a) (rawSlice p s n w j a) := by
  obtain ⟨hr,hu,_,_⟩ := F.forward_range hl
  obtain ⟨S,T⟩ := F.raw a n
  have hm : (rawSlice p s n r i a).mid = 0 := by
    apply le_antisymm _ S.center
    exact le_of_not_gt fun hh => hn.not_ge ((raw_mid F.ranges.1).mp hh).2
  have hh : (rawSlice p s n r i a).hi = 0 := by
    apply le_antisymm _ S.upper
    apply le_of_not_gt
    intro hx
    have := ((raw_upper F.ranges.1).mp hx).2
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hu
  have hi := F.ranges.2.2.2.2
  exact forward_cancel S T hm hh (show 0 < ((r-2*i:ℕ):ℝ)+2 by positivity)
    (edge_left hp (F.score.trans F.free) hi hr (by omega : t ≤ 1) ht)
    (F.forward_right hl hn)

end Trio

end Patterns.Weighted.AxisFlow
