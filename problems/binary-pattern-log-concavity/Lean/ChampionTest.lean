import Patterns.ChampionGlobal

/-!
At each switch both scores win among the permanent failures.
For the true band minimum the weight is eventually large. No
numerical onset is being assumed in those examples.
-/

noncomputable section
open Patterns Patterns.Weighted Patterns.Weighted.Axis Filter

example : Champion.Active 5 4 7 Champion.r 5 ∧
    Champion.Active 5 4 7 Champion.r 6 ∧ ¬Champion.Active 5 4 7 Champion.r 7 := by
  norm_num [Champion.Active,Champion.r,Champion.s]

example : Champion.Active 5 5 7 Champion.s 6 ∧
    Champion.Active 5 5 7 Champion.s 7 ∧ ¬Champion.Active 5 5 7 Champion.s 5 := by
  norm_num [Champion.Active,Champion.r,Champion.s]

example (z : ℝ) : Champion.Active 5 4 5 z 5 := by
  simp [Champion.Active]

example {c : Center} {z : ℝ} (hz : 200 ≤ z) :
    Champion.Minimum 5 4 7 z c ↔
      ∃ k, Champion.Active 5 4 7 z k ∧ Champion.Position 5 k c :=
  Champion.minimum_iff (Or.inl ⟨rfl,Or.inl rfl⟩) (by decide) hz

example : ∀ᶠ z : ℝ in atTop, ∀ c : Center,
    CriticalOrder.bandBest 5 4 6 c z ↔ Champion.Position 5 6 c :=
  Champion.winners (P:=5) (K:=4) (J:=6) (Or.inl ⟨rfl,Or.inl rfl⟩) (by decide)

example : ∀ᶠ z : ℝ in atTop, ∀ c : Center,
    CriticalOrder.bandBest 5 4 50 c z ↔
      c.p=5 ∧ c.base=false ∧ c.start=false ∧ c.k=7 ∧ c.n=16 :=
  Champion.winners (P:=5) (K:=4) (J:=50) (Or.inl ⟨rfl,Or.inl rfl⟩) (by decide)

example (h : Recovery.Estimate 6 5) :
    ∀ᶠ z : ℝ in atTop, IsLeast (values 6 5 z) (Champion.row 6 5 z) := by
  have hs : Slope.Exceptional 6 5 := Or.inr (Or.inl ⟨rfl,Or.inr rfl⟩)
  exact Champion.all_formula hs (Champion.safe_of_estimate hs h)
