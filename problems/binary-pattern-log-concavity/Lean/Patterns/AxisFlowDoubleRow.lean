import Patterns.AxisFlowDoubleBoundary

/-!
# Three exact row indices with a common rate

After the boundary shift, the three scale factors
still form a geometric progression. Thus their
product cancels in the minor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem DoubleRoot.row (h : DoubleRoot z t e) (hp : c.p=2)
    (hk : 1000000000000000000 ≤ c.k) (hi : c.k-1 ≤ i) (hu : i ≤ c.k+1)
    (hn : c.n=degreeAt c i+j) (hj : j ≤ 100004) :
    doubleFits (c.row z i) (doubleTarget t e c.k (i+rowShift c-boundary c) j) := by
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  have hs : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
  rw [← original c i h.nonneg,atLength,hp,show offset c=boundary c from rfl]
  unfold degreeAt at hn
  exact h.mixed hk (by omega) (by omega) (by omega) (by omega) hj hn (Space.boundary_le c)

theorem DoubleRoot.minor (h : DoubleRoot z t e) (k r : ℕ) (hd : 3 ≤ d) (hj : j ≤ d) :
    (2*(d:ℝ)+2)*(doubleTarget t e k r (j+4)*doubleTarget t e k (r+2) j) ≤
      (2*(d:ℝ)-1)*doubleTarget t e k (r+1) (j+2)^2 := by
  unfold doubleTarget
  rw [h.ratio (r+1),h.ratio r]
  have hh := mul_le_mul_of_nonneg_left (poisson_minor (doubleRate k e) hd hj)
    (sq_nonneg (t*doubleScale t e r))
  linarith only [hh]

end Patterns.Weighted.AxisFlow
