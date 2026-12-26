import Patterns.FiniteAxisMonotone
import Patterns.PathSupport
import Patterns.AxisFamilies

/-!
# Smaller parameter boxes from the upper neighbor

A center at or below the reference must have a supported upper neighbor.
For the shortest patterns, its minimum possible length is given by the
positive-activity path formula. All other patterns have the usual support.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Joint

variable {P K : ℕ} {c : Center} {z : ℝ}

theorem upper_row (hz : 0 ≤ z) (h : c.gap z ≤ reference P K z) :
    0 < c.row z (c.k+1) := by
  by_contra! ht
  have he := le_antisymm ht (c.row_nonneg _ hz)
  simp only [Center.gap,he,mul_zero,zero_div,sub_zero,mul_one] at h
  exact (reference_lt P K c.k z).not_ge h

theorem short_support (hp : c.p = 1) (hz : 0 ≤ z)
    (hi : 0 < c.row z (c.k+1)) : 3*(c.k+1) ≤ 2*c.n := by
  let w := c.atWeight 1 zero_le_one
  have h := (w.weighted_three_support hp c.n (c.k+1) c.hn (by omega)).mp
    ((c.row_transfer _ hz one_pos).2 hi)
  rw [if_pos (show 0 < w.z from one_pos),Family.index] at h
  omega

theorem fit_bound (hp : 1 ≤ P) (hz : 0 ≤ z) (hf : c.fits P K)
    (h : c.gap z ≤ reference P K z) :
    K ≤ (if P = 1 then 2*c.n/3 else c.n/2)-1 := by
  have hi := upper_row hz h
  obtain ⟨hp',hk⟩ := hf
  rcases eq_or_ne c.p 1 with hs|hs
  · have ht := short_support hs hz hi
    rw [if_pos (show P = 1 by omega)]
    omega
  have ht := (c.support_fixed hz (by omega) _).mp hi
  split <;> omega

end Patterns.Weighted.FiniteAxis
