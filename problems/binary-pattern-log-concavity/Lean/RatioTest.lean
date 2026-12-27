import Patterns.RatioDichotomy
import Patterns.SlopeExceptions

/-!
The binomial bound at the diagonal, the two sides of the full-axis
criterion, and an example where a finite set of violating centers
coexists with a bounded validity set.
-/

noncomputable section
open Patterns Patterns.Weighted Patterns.Weighted.Axis Filter Set

example {x : ℕ} (hx : 5 < x) : Ratio.A 5 7 x < 4/175 := by
  have h := Ratio.bound (p:=5) (t:=7) (m:=7) hx (by decide) (by decide) le_rfl
  norm_num at h
  exact h

example {t x : ℕ} (ht : 7 ≤ t) (hx : 5 < x) : Ratio.A 5 t x < 4/175 := by
  have h := Ratio.bound (m:=7) hx (by decide) (by decide) ht
  norm_num at h
  exact h

example : Ratio.needed Slope.word5_5 = 16 := by decide

example : (Ratio.violations 5 4 9).Finite ∧ BddAbove (valid 5 4) :=
  ⟨(Ratio.finite_iff (by decide) (by decide) (by decide)).mpr (by decide),
    Slope.bounded (by decide) (by decide) (.inr (.inl ⟨rfl,.inl rfl⟩))⟩

example : ¬(Ratio.pairs 4 4 9).Finite := by
  rw [Ratio.pairs_iff (by decide) (by decide) (by decide)]
  decide

example : ∀ᶠ z : ℝ in atTop, ∀ c : Center, c.fits 5 4 → c.k ≤ 7 → 0 < c.row z c.k →
    c.gap z ≤ reference 5 4 z → c ∈ Ratio.candidates 5 4 7 :=
  Ratio.table (by decide) (by decide) (by decide) 7

example {P K J : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    (Ratio.pairs P K J).Finite ↔ (Ratio.violations P K J).Finite :=
  (Ratio.pairs_iff hp hk hj).trans (Ratio.finite_iff hp hk hj).symm
