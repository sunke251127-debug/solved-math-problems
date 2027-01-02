import Patterns.AxisFlowPackFiveClear

/-!
# Normalizing the two possible forward ratios

The numerator and denominator include the gain when it is used.
Both cases share the same lower bounds for the previous hit and
for the variance correction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace FiveCheck
open Packed

variable {s q j d t e : ℝ}

def up (bonus : Bool) (s q d t : ℝ) :=
  let N := q*(3*s+6)*((t+3*d)*(t+3*d+1))
  if bonus then N*(5*s) else N

def down (bonus : Bool) (s q d : ℝ) :=
  let B := (q+d)*(3*s+5)
  if bonus then B*(5*s+7*(d-1)) else B

def factor (bonus : Bool) (s q d t : ℝ) :=
  up bonus s q d t / (down bonus s q d * ((t+1)*(t+2)))

def cost (s q j d t : ℝ) :=
  (s+2)*(q+j+d+1)*cubic (s+q) t /
    (250*s*(3*(s+2-j)*(q+1)*(q+2)*(t+3))*((t+1)*(t+2)))

def credit (s j d t : ℝ) :=
  (14*s-2*(2*t+3*d+34))/(s*(2*j+d)*(2*t+3*d+34))

def fee (d t : ℝ) := (2*(2*t+3*d)+337)/(2*(2*t+3*d)+288)

theorem from_sign (bonus : Bool) (hs : 0 < s) (hq : 0 < q) (hj : 0 ≤ j)
    (hd : 1 ≤ d) (ht : 0 ≤ t) (hu : j < s+2) (he : s=q+2*(j+d)-1+e)
    (h : 0 ≤ form bonus q j d t e) :
    fee d t*(factor bonus s q d t-1)^2 ≤
      d^2*(cost s q j d t+credit s j d t)*factor bonus s q d t := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hb : 0 < down bonus s q d := by
    have hx := sub_nonneg.mpr hd
    unfold down
    dsimp only
    split <;> positivity
  have hz : 0 < 3*(s+2-j)*(q+1)*(q+2)*(t+3) :=
    by have := sub_pos.mpr hu; positivity
  refine clear_test (N:=up bonus s q d t) (D:=d) (Q:=q+j+d+1) (P:=cubic (s+q) t)
    (F:=2*(2*t+3*d)+337) hs hb (by positivity : 0 < (t+1)*(t+2)) hz
    (by positivity : 0 < 2*j+d) (by positivity : 0 < 2*t+3*d+34)
    (by positivity : 0 < 2*(2*t+3*d)+288) ?_
  unfold form at h
  dsimp only at h
  rw [← he] at h
  exact h

end FiveCheck
end Patterns.Weighted.AxisFlow
