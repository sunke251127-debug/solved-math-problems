import Patterns.FiniteAxisUniversal
import Patterns.JointOdd

/-!
# Monotonicity in both cutoffs

A strict failure for some lower bounds also fails for the strongest
bounds admitting the observation itself. The converse is not used.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Low Family

variable {P K p k j : ℕ} {z : ℝ}

theorem le_odd (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hl : P ≤ p) (hr : K ≤ j) (ho : j%2 = 1) :
    reference P K z ≤ oddGap j (z/(p:ℝ)^2) := by
  let w := shortest p (hp.trans hl) z hz
  have hw : P ≤ w.a+w.b := by simpa [w,shortest] using hl
  rw [reference_eq hp hk hz,← shortest_odd_limit p (hp.trans hl) z hz j ho]
  exact w.envelope_le_column P hp z hz hw le_rfl K j hk hr

theorem le_flat (hk' : K ≤ k) (P : ℕ) (z : ℝ) :
    reference P K z ≤ scale 1 k := by
  rcases hk'.eq_or_lt with rfl|h
  · exact min_le_left _ _
  exact (min_le_left _ _).trans (Joint.scale_strict h).le

theorem monotone (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hl : P ≤ p) (hr : K ≤ k) :
    reference P K z ≤ reference p k z :=
  le_min (le_flat hr _ _) (le_odd hp hk hz hl (hr.trans (le_firstOddAtLeast k))
    (firstOddAtLeast_odd k))

end Patterns.Weighted.FiniteAxis
