import Patterns.RecoveryTransfer

/-!
The small decision reads only P and K. Even in the large example
the proof of the scan result never enumerates the candidate rows.
-/

noncomputable section
open Patterns Patterns.Weighted Patterns.Weighted.Axis Filter Set

example : Recovery.returns 5 4 = false ∧ Recovery.returns 5 5 = false ∧
    Recovery.returns 6 4 = false ∧ Recovery.returns 6 5 = false ∧
    Recovery.returns 7 4 = false ∧ Recovery.returns 7 6 = false := by decide

example : Recovery.returns 5 3 = true ∧ Recovery.returns 6 3 = true ∧
    Recovery.returns 7 5 = true ∧ Recovery.returns 7 7 = true ∧
    Recovery.returns 8 6 = true ∧ Recovery.returns 1 1 = true := by decide

example : Recovery.returns 25 558 = false ∧ Recovery.returns 381289 116 = true := by decide

example : Space.obstruction 381289 116 500 = false := by
  rw [Recovery.closed_form (by decide) (by decide) (by decide)]
  decide

example : ¬BddAbove (LongPattern.window 7 5 11) := by
  rw [Recovery.unbounded_iff (by decide) (by decide) (by decide),← Recovery.returns_iff]
  decide

example : ∀ᶠ z : ℝ in atTop, ∀ c : Center, c.fits 7 5 → c.k ≤ 100 → 0 < c.row z c.k →
    reference 7 5 z < c.gap z :=
  Recovery.strict (by decide) (by decide) ((Recovery.returns_iff 7 5).mp (by decide)) 100

example (h : Recovery.Estimate 1 1) : ∀ᶠ z : ℝ in atTop, z ∈ valid 1 1 :=
  (Recovery.valid_of_estimate (by decide) (by decide) h).mpr
    ((Recovery.returns_iff 1 1).mp (by decide))

example {P K : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : Recovery.Good P K)
    (h : ¬Recovery.StrictTail P K) : Recovery.Escape P K := by
  by_contra he
  exact h ((Recovery.strict_tail_iff hp hk).mpr ⟨hs,he⟩)
