import Patterns.AxisFlowSevenChecks

/-!
# Coverage of the seven coefficient checks

Here h is five times the index separation. In the middle
range the unit gap between two integers ensures that the
last substitution uses nonnegative coordinates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Packed

variable {a b c d x t h : ℝ}

namespace Seven

theorem unit_valid (hx : 5 ≤ x) (ht : 0 ≤ t) : 0 ≤ unitTest x t := by
  rcases le_total (5+t) x with hl|hl
  · have he := unit_left (sub_nonneg.mpr hl) ht
    rwa [show 5+(x-(5+t))+t=x by ring] at he
  have he := unit_right (sub_nonneg.mpr hx) (show 0 ≤ t-(x-5) by linarith only [hl])
  rwa [show 5+(x-5)=x by ring,show x-5+(t-(x-5))=t by ring] at he

theorem early_valid (ht : 0 ≤ t) (hh : 10 ≤ h) (hx : t+h ≤ x) :
    0 ≤ earlyTest x t h := by
  rcases le_total (2*t+h) x with hu|hu
  · have he := early_left (sub_nonneg.mpr hu) ht (sub_nonneg.mpr hh)
    rwa [show 10+2*t+(x-(2*t+h))+(h-10)=x by ring,
      show 10+(h-10)=h by ring] at he
  have he := early_right (sub_nonneg.mpr hx) (sub_nonneg.mpr hu) (sub_nonneg.mpr hh)
  rwa [show 10+2*(x-(t+h))+(2*t+h-x)+(h-10)=x by ring,
    show x-(t+h)+(2*t+h-x)=t by ring,
      show 10+(h-10)=h by ring] at he

theorem middle_valid (hx : 5 ≤ x) (ht : 0 ≤ t) (hh : 10 ≤ h)
    (hu : x+1 ≤ t+h) : 0 ≤ middleTest x t h := by
  rcases le_total (x-5) t with hl|hl
  · have he := middle_left (sub_nonneg.mpr hx) (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)
    rwa [show 5+(x-5)=x by ring,
      show x-5+(t-(x-5))=t by ring,
      show 10+(h-10)=h by ring] at he
  have ha : 0 ≤ x-(5+t) := by linarith only [hl]
  have hc : 0 ≤ h-(6+(x-(5+t))) := by linarith only [hu]
  have he := middle_right ha ht hc
  rwa [show 5+t+(x-(5+t))=x by ring,
      show 6+(x-(5+t))+(h-(6+(x-(5+t))))=h by ring] at he

theorem late_valid (hx : 5 ≤ x) (hh : 10 ≤ h) (hu : 9*(x-5) ≤ 8*t) :
    0 ≤ lateTest x t h := by
  let a := (x-5)/8
  have ha : 0 ≤ a := by unfold a; linarith only [hx]
  have hb : 0 ≤ t-9*a := by unfold a; linarith only [hu]
  have he := late_check ha hb (sub_nonneg.mpr hh)
  rwa [show 5+8*a=x by unfold a; ring,show 9*a+(t-9*a)=t by ring,
      show 10+(h-10)=h by ring] at he

end Seven

end Patterns.Weighted.AxisFlow
