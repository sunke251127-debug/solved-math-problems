import Patterns.AxisFlowPivotMoveTest
import Patterns.AxisFlowPivotWider

/-!
# Uniform comparison at every width from seven

The scaled forward estimate covers the last positive case.
At both endpoints use the comparisons from width six.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.seven_forward (F : PairFrame p k s r w i j) (hp : 7 ≤ p)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    ScoreSlice.Pays k i j (1/3) 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  have hr := (F.raised_forward_range hl).1
  have hw := F.left_le
  have hj := F.lt
  have hs := F.free
  exact F.raised_move_pay (by omega) (by norm_num)
    (SevenMoment.rate hp (F.score.trans hs) (by omega : 1 ≤ r-2*i) (by omega) t) hl ht

theorem lift_seven (hp : 7 ≤ c.p) (hk : 4 ≤ c.k) : LiftPairs c (1/3) 0 := by
  apply lift_of_frame (by omega) hk
  intro r w i j F
  apply F.raised_pay _ _ (by norm_num) le_rfl
  · intro h hn
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
    exact F.seven_forward hp h ht
  · exact fun h hi => F.six_reverse (by omega) hi h
  · exact fun h hn => F.pivot_edge (by omega) h hn
  exact fun h hi => F.fifth_edge (by omega) h hi

theorem seven_gap (hp : 7 ≤ c.p) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    ((c.k:ℝ)+1)/((orderAt c:ℝ)+1)-z/3 ≤ c.gap z := by
  linarith only [(lift_seven hp hk).gap (by norm_num) le_rfl hz hi]

end Patterns.Weighted.AxisFlow
