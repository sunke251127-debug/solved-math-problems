import Patterns.PermanentSharp

/-!
The maximum score and length occur together. Changing the
orientation at that same width and score can remove the failure.
The last two tests separate a fixed band from unrestricted scores.
-/

noncomputable section
open Patterns Patterns.Weighted Patterns.Weighted.Axis Filter

example : Permanent.marked 5 4 14 false false = true ∧
    Permanent.marked 5 4 14 false true = false ∧
    Permanent.marked 5 4 14 true false = false ∧
    Permanent.marked 5 4 14 true true = false := by decide

example : ∃ t, Slope.Crossing 5 4 Permanent.longest t :=
  Permanent.listed_longest.crossing

example : ∀ᶠ z : ℝ in atTop, Joint.fails 5 4 Permanent.longest z :=
  Permanent.listed_longest.eventually

example : ¬Permanent.High 5 4 13 := Permanent.thirteen

example {P K : ℕ} (hp : 1 ≤ P) (hj : firstOddAtLeast K ≤ P)
    {c : Center} (h : ∃ᶠ z : ℝ in atTop, Joint.fails P K c z) :
    c.p=P ∧ c.k≤14 ∧ c.n≤30 := by
  have hs := (Permanent.frequent_iff hp hj).mp h
  exact ⟨hs.width,Nat.le_of_lt_succ hs.scores.2,hs.short⟩

example : ∀ᶠ z : ℝ in atTop,
    Space.failing 6 4 100 z = {c | Permanent.Listed 6 4 c} :=
  Permanent.stable (by decide) (by decide) (by decide) (by decide)

example (h : Recovery.Estimate 7 6) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center,
      Joint.fails 7 6 c z ↔ Permanent.Listed 7 6 c :=
  Permanent.all_of_estimate (by decide) (by decide) (by decide) h
