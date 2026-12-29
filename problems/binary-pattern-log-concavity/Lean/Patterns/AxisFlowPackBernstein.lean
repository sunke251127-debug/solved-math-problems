import Patterns.AxisFlowPackCubic

/-!
# Degree elevation for a cubic on the unit interval

The cubic is tested in the degree four Bernstein
basis. This basis gives five inequalities with
natural coefficients and covers both endpoints.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset Polynomial

def certify (w n : ℕ) (p : Cubic Pair) : Bool :=
  accepts w n p.zero &&
  (accepts w n (num 4*p.zero+p.one) &&
  (accepts w n (num 6*p.zero+num 3*p.one+p.two) &&
  (accepts w n (num 4*p.zero+num 3*p.one+num 2*p.two+p.three) &&
   accepts w n (p.zero+p.one+p.two+p.three))))

structure Nonnegative (q : Cubic ℝ) : Prop where
  left : 0 ≤ q.zero
  firstInner : 0 ≤ 4*q.zero+q.one
  middle : 0 ≤ 6*q.zero+3*q.one+q.two
  lastInner : 0 ≤ 4*q.zero+3*q.one+2*q.two+q.three
  right : 0 ≤ q.zero+q.one+q.two+q.three

theorem Nonnegative.bound {q : Cubic ℝ} {t : ℝ} (h : Nonnegative q)
    (ht : 0 ≤ t) (hu : t ≤ 1) : 0 ≤ valueAt q t := by
  have hh := sub_nonneg.mpr hu
  unfold valueAt
  linarith only [mul_nonneg h.left (pow_nonneg hh 4),
    mul_nonneg h.firstInner (mul_nonneg ht (pow_nonneg hh 3)),
    mul_nonneg h.middle (mul_nonneg (sq_nonneg t) (sq_nonneg (1-t))),
    mul_nonneg h.lastInner (mul_nonneg (pow_nonneg ht 3) hh),
    mul_nonneg h.right (pow_nonneg ht 4)]

end Packed
end Patterns.Weighted.AxisFlow
