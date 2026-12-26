import Patterns.WeightedFamily

/-!
# From a normalized cross inequality to a lower bound on the gap

For either choice of scale, write t for the multiplier of the
gap and g for the column limit. The gain is (t−g) times the
retained fraction.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern

theorem gap_algebra {s a b c x y z l e : ℝ}
    (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hb : 0 < b) (hl : 0 < l)
    (h : (s+1)*(a/x)*(c/z) ≤ s*(1-e)*(b/y)^2) :
    let t := l*(s+1)
    let g := l*(1+s*(y^2-x*z)/y^2)
    g < t ∧ g+(t-g)*e ≤ t*(1-a*c/b^2) := by
  dsimp
  constructor
  · field_simp
    linarith only [show 0 < s*x*z by positivity]
  field_simp at h ⊢
  linarith only [h]

variable {Z : ℝ} (w : Family Z) (useDegree : Bool) (k : ℕ)

def multiplier : ℝ :=
  (if useDegree then (k:ℝ)+w.model.degreeShift else k)+1

theorem multiplier_eq :
    multiplier w useDegree k =
      scale (w.correction useDegree) k * ((k:ℝ)+w.model.degreeShift+1) := by
  unfold multiplier scale Family.correction
  cases useDegree <;> simp only [Bool.false_eq_true,if_false,if_true] <;> field_simp <;> ring

theorem scale_pos : 0 < scale (w.correction useDegree) k := by
  unfold scale Family.correction
  split <;> positivity

end Patterns.Weighted.LongPattern
