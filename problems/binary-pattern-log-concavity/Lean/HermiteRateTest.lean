import Patterns.HermiteRateSequences

/-!
The sign threshold and the largest normalized loss occur at
different indices. These examples also deal with varying indices.
-/

noncomputable section
open Patterns.Weighted.HermiteRate Filter
open scoped Topology

example : IsLUB (rangeOf false) (2/3) := sharp false
example : IsLUB (rangeOf true) (40/147) := sharp true

example {a : ℝ} (ha : 0 < a) : loss true 20 a < 15/56 :=
  outside (by decide) ha (show ¬special true 20 by change ¬(20:ℕ)=10; decide)

example {a : ℝ} (ha : 0 < a) : loss false 7 a < 3/5 :=
  outside (by decide) ha (show ¬special false 7 by change ¬((7:ℕ)=3 ∨ 7=5); decide)

example : Tendsto (loss true 10) (𝓝[>] 0) (𝓝 (40/147)) :=
  special_limit (e:=true) (m:=10) rfl

example : Tendsto (loss true 12) (𝓝[>] 0) (𝓝 (15/56)) := by
  change Tendsto (loss true (index true 4)) (𝓝[>] 0) (𝓝 (runnerUp true))
  rw [← second.2]
  exact limit true 4

example {M : ℕ → ℕ} {A : ℕ → ℝ} (hm : ∀ i, 3 ≤ M i) (ha : ∀ i, 0 < A i) :
    Tendsto (fun i => loss false (M i) (A i)) atTop (𝓝 (2/3)) ↔
    (∀ᶠ i in atTop, M i = 3 ∨ M i = 5) ∧ Tendsto A atTop (𝓝[>] 0) :=
  optimal_iff (e:=false) hm ha

example {M : ℕ → ℕ} {A : ℕ → ℝ} (hm : ∀ i, 3 ≤ M i) (ha : ∀ i, 0 < A i) :
    Tendsto (fun i => loss true (M i) (A i)) atTop (𝓝 (40/147)) ↔
    (∀ᶠ i in atTop, M i = 10) ∧ Tendsto A atTop (𝓝[>] 0) :=
  optimal_iff (e:=true) hm ha
