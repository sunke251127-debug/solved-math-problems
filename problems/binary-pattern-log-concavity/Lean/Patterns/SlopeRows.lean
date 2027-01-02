import Patterns.SlopeCrossing
import Patterns.FiniteAxisRows

/-!
# Read a line and certify a bracket from three integer coefficient lists

The constant middle row has a trailing zero in the untrimmed
integer list. The two endpoint comparisons only use rational numbers.
The crossing theorem extends them to the whole nonnegative axis.
-/

noncomputable section
namespace Patterns.Weighted.Slope
open Axis Joint FiniteAxis.IntPoly Set

variable {P K : ℕ} {c : Center} {a b u v : ℝ}

theorem from_counts (hc : c.fits P K) (l d m r : ℕ) (hm : 0 < m)
    (hl : FiniteAxis.IntPoly.counts c.base c.start c.p c.n (c.k-1) = [(l:ℤ),(d:ℤ)])
    (hm' : FiniteAxis.IntPoly.counts c.base c.start c.p c.n c.k = [(m:ℤ),0])
    (hr : FiniteAxis.IntPoly.counts c.base c.start c.p c.n (c.k+1) = [(r:ℤ)])
    (ha : a = ((c.k:ℝ)+1)*(1-l*(r:ℝ)/(m:ℝ)^2))
    (hb : b = ((c.k:ℝ)+1)*d*r/(m:ℝ)^2)
    (hs : Ray.rate P (firstOddAtLeast K) < b) :
    Descends P K c ∧ ∀ z : ℝ, 0 ≤ z → c.gap z = a-b*z := by
  have h (z : ℝ) (hz : 0 ≤ z) : c.row z c.k = m := by
    rw [← value_counts c hz,hm']
    simp [value]
  have hh (z : ℝ) (hz : 0 ≤ z) : c.gap z = a-b*z := by
    rw [Center.gap,h z hz,← value_counts c hz,← value_counts c hz,hl,hr,ha,hb]
    simp only [value,Int.cast_natCast,mul_zero,add_zero,div_eq_mul_inv]
    ring
  refine ⟨⟨hc,?_,a,b,hs,hh⟩,hh⟩
  intro z hz
  rw [h z hz]
  positivity

theorem bracket (hp : 1 ≤ P) (hk : 1 ≤ K)
    (h : Descends P K c ∧ ∀ z : ℝ, 0 ≤ z → c.gap z = a-b*z)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : Low.oddGap (firstOddAtLeast K) (u/(P:ℝ)^2) < a-b*u)
    (hr : a-b*v < reference P K v) :
    ∃ t ∈ Ioo u v, Crossing P K c t := by
  obtain ⟨t,ht⟩ := h.1.crossing hp hk
  refine ⟨t,ht.enclose hu ?_ hv ?_,ht⟩
  · rw [h.2 _ hu]
    exact (min_le_right _ _).trans_lt hl
  rwa [h.2 _ hv]

end Patterns.Weighted.Slope
