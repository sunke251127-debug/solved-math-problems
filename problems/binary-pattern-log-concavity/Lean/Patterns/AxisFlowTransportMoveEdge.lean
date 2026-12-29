import Patterns.AxisFlowTransportMoveLeft

/-!
# The forward edge with slope four fifths

The central and right coefficients of the earlier slice are
zero. Only the left coefficient and the preceding hit count
remain in the payment.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.move_edge (F : PairFrame p k s r w i j)
    (hp : 5 ≤ p) (hp' : p ≤ 8)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (hn : n < sliceStart p s r i a) :
    ScoreSlice.Pays k i j (4/5) 0 (rawSlice p s n r i a) (rawSlice p s n w j a) := by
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
    (move_left hp hp' (F.score.trans F.free) hi hr (by omega : t ≤ 1) ht)
    (F.forward_right hl hn)

end Patterns.Weighted.AxisFlow
