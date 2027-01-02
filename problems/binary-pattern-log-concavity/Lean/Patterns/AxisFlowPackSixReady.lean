import Patterns.AxisFlowPackSixClear

/-!
# Recovering the real inequality from the polynomial sign

The score offset fixes the number of free positions.
Substitute it before applying the common denominator identity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Packed

namespace SixCheck

theorem from_sign {q j d t s e : ℝ} (b : Bool) (hs : 0 < s) (hq : 0 < q) (hj : 0 ≤ j)
    (hd : 1 ≤ d) (ht : 0 ≤ t) (hu : j < s+2) (he : s=q+2*(j+d)-1+e)
    (h : 0 ≤ form b q j d t e) :
    25/24*(factor b s q d t-1)^2 ≤
      (d^2*base b s q j d t+d*keep b d*correction s j d t)*factor b s q d t := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hb : 0 < down b s q d := by
    have hx : 0 < s+q-1+3*d := by linarith only [hs,hq,hd]
    unfold down
    dsimp only
    split <;> positivity
  have hg : 0 < (s+2-j)*(q+1)*(q+2) := by have := sub_pos.mpr hu; positivity
  have hz : 0 < bottom b t := by cases b <;> norm_num [bottom,scale] <;> positivity
  refine clear (N:=up b s q d t) (d:=d) (Q:=q+j+d+1) (P:=top b (s+q) t)
    (V:=keep b d) hs hb (by positivity : 0 < (t+1)*(t+2)) hg hz
    (by positivity : 0 < 2*j+d) (by positivity : 0 < t+2*d+31) ?_
  unfold form at h
  dsimp only at h
  rw [← he] at h
  exact h

end SixCheck

end Patterns.Weighted.AxisFlow
