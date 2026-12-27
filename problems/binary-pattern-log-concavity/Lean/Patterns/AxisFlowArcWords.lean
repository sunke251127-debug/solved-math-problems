import Patterns.AxisFlowArcBoundary

/-!
# Recovering counts and conditional means

These circle formulas use the original length n
rather than the length after subtracting the orientation
offset. The coefficient of the length mark is free.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X : ℂ}

def arcWords (c : Center) (i : ℕ) (z : ℝ) :=
  arcRow c.p (i+degreeShift c) (i+rowShift c) (offset c) z (boundary c)

def arcWordsMark (c : Center) (i : ℕ) (z t : ℝ) :=
  arcRowMark c.p (i+degreeShift c) (i+rowShift c) (offset c) z (boundary c) t z

theorem arc_words (c : Center) (i : ℕ) (z : ℝ) :
    ArcSeries (fun n => atLength main c n i z) (arcWords c i z) :=
  arc_row _ _ _ _ _ _

theorem arc_words_mark (c : Center) (i : ℕ) (z t : ℝ) :
    ArcSeries (fun n => t*n*atLength main c n i z + z*atLength marked c n i z)
      (arcWordsMark c i z t) :=
  arc_row_mark _ _ _ _ _ _ _ _

theorem arc_count (c : Center) (i : ℕ) (hx : 0 < x) (hu : x < 1) (hz : 0 ≤ z) :
    arcScan x c.n (arcWords c i z) = (c.row z i:ℂ)*(x:ℂ)^c.n := by
  rw [(arc_words c i z).scan hx hu,original c i hz]

theorem arc_mean (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (hi : 0 < c.row z i) (t : ℝ) :
    arcScan x c.n (arcWordsMark c i z t) =
      (↑(t*c.n+mean c i z):ℂ)*arcScan x c.n (arcWords c i z) := by
  rw [(arc_words_mark c i z t).scan hx hu,original c i hz.le,marked_mean hz hi,
    arc_count c i hx hu hz.le,← add_mul,Complex.ofReal_mul,mul_assoc]

theorem empty_length (c : Center) (hi : 1 ≤ i) (z : ℝ) :
    atLength main c 0 i z = 0 := by
  have he (r : ℕ) : main c.p 0 (i+degreeShift c) r (offset c) z = 0 :=
    no_space _ _ _ _ _ _ (by omega) (Nat.zero_le _)
  simp [atLength,mix,front,he]

end Patterns.Weighted.AxisFlow
