import Patterns.AxisFlowArcValues

/-!
# Circle formulas for the gap and both slope bounds

Nine real readings suffice at a positive contact.
The two choices of sign may use different radii
and different markings. Neither requires a
derivative in the length variable.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X : ℂ}

variable (A : ArcPanel)

def ArcPanel.bound (c : Center) (z x : ℝ) :=
  arcSlope c.k x (A.adjust/A.amplify) (A.basic c z x) (A.shifted c z x) (A.marked c z x)

theorem ArcPanel.gap (hz : 0 ≤ z) (hi : 0 < c.row z c.k) (hx : 0 < x) :
    arcScore c.k x (A.basic c z x) = c.gap z := by
  rw [A.basic_eq c hz x,A.score hx hi]

theorem ArcPanel.bound_eq (hk : 2 ≤ c.k) (hn : 2 ≤ c.n) (hz : 0 < z)
    (h : Supported c z) (hx : 0 < x) : A.bound c z x = A.estimate c z := by
  rw [ArcPanel.bound,A.basic_eq c hz.le,A.shifted_eq hk hn hz.le h,
    A.marked_eq hk hn hz h,A.slope hx h.2.1]

theorem ArcPanel.bound_lower {d : LocalAxis.Side} (h : Point P K d z c)
    (hk : 2 ≤ c.k) (hz : 0 < z) (hx : 0 < x) (hw : 0 ≤ A.adjust) :
    A.bound c z x ≤ fall c.gap z :=
  (A.bound_eq hk h.length hz h.rows hx).le.trans (A.lower h hz hw)

theorem ArcPanel.bound_upper {d : LocalAxis.Side} (h : Point P K d z c)
    (hk : 2 ≤ c.k) (hz : 0 < z) (hx : 0 < x) (hw : A.adjust ≤ 0) :
    fall c.gap z ≤ A.bound c z x :=
  (A.upper h hz hw).trans (A.bound_eq hk h.length hz h.rows hx).ge

end Patterns.Weighted.AxisFlow
