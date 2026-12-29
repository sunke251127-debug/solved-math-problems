import Patterns.AxisFlowSixEdgeSides

/-!
# The forward boundary at width six

The disappearing middle and upper entries leave a single
product. The two bounds now cancel the shared factors.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixEdge

theorem short_edge (F : PairFrame 6 k s r w i j)
    (hl : (rawSlice 6 s n r i a).forward (rawSlice 6 s n w j a))
    (hn : n < sliceStart 6 s r i a) :
    ScoreSlice.Pays k i j (4/27) 0 (rawSlice 6 s n r i a) (rawSlice 6 s n w j a) := by
  obtain ⟨hr,hu,_,_⟩ := F.forward_range hl
  obtain ⟨S,T⟩ := F.raw a n
  have hm : (rawSlice 6 s n r i a).mid = 0 := by
    apply le_antisymm _ S.center
    exact le_of_not_gt fun hh => hn.not_ge ((raw_mid F.ranges.1).mp hh).2
  have hh : (rawSlice 6 s n r i a).hi = 0 := by
    apply le_antisymm _ S.upper
    apply le_of_not_gt
    intro hx
    have := ((raw_upper F.ranges.1).mp hx).2
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hu
  have hi := F.ranges.2.2.2.2
  let q := ((r-2*i:ℕ):ℝ)
  have hx : 0 ≤ q := by unfold q; positivity
  exact forward_cancel S T hm hh (show 0 < (q+2)*(s+q+2)*(s+q+3) by positivity)
    (short_left (F.score.trans F.free) hi hr (by omega : t ≤ 1) ht)
    (short_right F hl hn)

end SixEdge

end Patterns.Weighted.AxisFlow
