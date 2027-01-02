import Patterns.ThreeBitRestricted

/-!
At large weights the first odd score remains the only winner
even when the band extends far past it. Ties in the slope are
broken at every positive weight. The last example shows the
hypothesis for the unrestricted result.
-/

noncomputable section
open Patterns Patterns.Weighted Patterns.Weighted.Axis Filter
open scoped Topology

example : ThreeBit.top 3 = 24/25 ∧ ThreeBit.top 5 = 6/7 ∧ ThreeBit.top 7 = 22/27 := by
  norm_num [ThreeBit.top,ThreeBit.best,ThreeBit.slope]

example {c e : Center} {z : ℝ} (hz : 0 < z)
    (hc : ThreeBit.Position 3 3 c) (he : ThreeBit.Position 3 2 e) :
    c.gap z < e.gap z :=
  ThreeBit.resolve (j:=3) (d:=2) (.inl ⟨rfl,rfl⟩) hc he hz

example {c e : Center} {z : ℝ} (hz : 0 < z)
    (hc : ThreeBit.Position 5 2 c) (he : ThreeBit.Position 5 1 e) :
    c.gap z < e.gap z :=
  ThreeBit.resolve (j:=5) (d:=1) (.inr ⟨rfl,rfl⟩) hc he hz

example : ∀ᶠ z : ℝ in atTop, ∀ c : Center, CriticalOrder.bandBest 1 2 50 c z ↔
    c.p=1 ∧ c.base=true ∧ c.start=true ∧ c.k=3 ∧ c.n=10 :=
  ThreeBit.winners (K:=2) (J:=50) (by decide) (by decide)

example : ∀ᶠ z : ℝ in atTop, ∀ c : Center, CriticalOrder.bandBest 1 5 5 c z ↔
    c.p=1 ∧ c.base=true ∧ c.start=true ∧ c.k=5 ∧ c.n=12 :=
  ThreeBit.winners (K:=5) (J:=5) (by decide) (by decide)

example : ∀ᶠ z : ℝ in atTop, ∀ c : Center, CriticalOrder.bandBest 1 100 150 c z ↔
    c.p=1 ∧ c.base=true ∧ c.start=true ∧ c.k=101 ∧ c.n=155 :=
  ThreeBit.winners (K:=100) (J:=150) (by decide) (by decide)

example : Tendsto (fun z : ℝ => -sInf (LongPattern.scores 1 6 8 z) / z) atTop (𝓝 (22/27)) := by
  rw [← show ThreeBit.top (firstOddAtLeast 6) = 22/27 by
    norm_num [firstOddAtLeast,ThreeBit.top,ThreeBit.best,ThreeBit.slope]]
  exact ThreeBit.limit (by decide) (by decide)

example : IsLUB (ThreeBit.losses 1) (4/3) := by
  simpa [DimerSign.cap] using ThreeBit.cap_lub 1

example : IsLUB (ThreeBit.losses 3) (24/25) := by
  simpa [DimerSign.cap,firstOddAtLeast,ThreeBit.exact_value] using ThreeBit.cap_lub 3

example :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center, ThreeBit.wins 4 c z ↔
      c.p=1 ∧ c.base=true ∧ c.start=true ∧ c.k=5 ∧ c.n=12 :=
  ThreeBit.restricted (K:=4) (by decide)

example (h : Recovery.Estimate 2 4) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center, Joint.optimizer 1 4 c z ↔
      c.p=1 ∧ c.base=true ∧ c.start=true ∧ c.k=5 ∧ c.n=12 :=
  ThreeBit.from_longer (K:=4) (by decide) h
