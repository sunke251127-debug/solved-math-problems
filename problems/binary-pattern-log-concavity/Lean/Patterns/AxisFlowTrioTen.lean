import Patterns.AxisFlowTrioEdge

/-!
# The third comparison from width ten

The reverse direction uses the previous-hit estimate
and the boundary needs only the width times its predecessor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length SevenMoment

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Trio

theorem reverse_ten (F : PairFrame p k s r w i j)
    (hp : 10 ≤ p) (hr : 2*i ≤ r)
    (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a)) :
    ScoreSlice.Pays k i j (4/27) 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (F.raised_reverse_range hl).2.1
  apply F.scaled_reverse (by omega) hr hl (by omega : n=sliceStart p s r i a+(t+2))
  have hx : 10 ≤ (p:ℝ) := by exact_mod_cast hp
  linarith only [pow_le_pow_left₀ (by norm_num) hx 2,
    shift_previous (by omega : 5 ≤ p) (F.score.trans F.free) (r-2*i) (t+2)]

theorem forward_ten (F : PairFrame p k s r w i j) (hp : 10 ≤ p)
    (hl : (raisedRaw p s n r i a).forward (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+t) :
    ScoreSlice.Pays k i j (4/27) 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  have hr := (F.raised_forward_range hl).1
  have hw := F.left_le
  have hj := F.lt
  have hs := F.free
  exact F.raised_move_pay (by omega) (by norm_num)
    (Trio.rate hp (F.score.trans hs) (by omega : 1 ≤ r-2*i) (by omega) t) hl ht

theorem lift_ten (hp : 10 ≤ c.p) (hk : 4 ≤ c.k) : LiftPairs c (4/27) 0 := by
  apply lift_of_frame (by omega) hk
  intro r w i j F
  apply F.raised_pay _ _ (by norm_num) le_rfl
  · intro h hn
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
    exact forward_ten F hp h ht
  · exact fun h hi => reverse_ten F hp hi h
  · exact fun h hn => Trio.forward_edge F (by omega : 7 ≤ c.p) h hn
  have hp' : 10 ≤ (c.p:ℝ) := by exact_mod_cast hp
  exact fun h hi => F.reverse_edge (by nlinarith) h hi

theorem ten_gap (hp : 10 ≤ c.p) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    ((c.k:ℝ)+1)/((orderAt c:ℝ)+1)-4*z/27 ≤ c.gap z := by
  linarith only [(lift_ten hp hk).gap (by norm_num) le_rfl hz hi]

end Trio

end Patterns.Weighted.AxisFlow
