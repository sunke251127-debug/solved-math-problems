import Patterns.FixedRateAll

noncomputable section
open Patterns.Weighted Patterns.Weighted.FixedRate Filter Topology

example {c : Axis.Center} (hp : 2 ≤ c.p) :
    Tendsto (fun z : ℝ => -c.gap z / z) atTop (𝓝 (rate c)) :=
  limit hp

example {c : Axis.Center} (hp : 4 ≤ c.p) :
    ((c.k:ℝ)+2)*rate c < 1/2 :=
  half_all hp

example : test 4 = 4/27 := by norm_num [test]

example (K : ℕ) : IsLUB (values 4 K) (1/2) := half_lub le_rfl (by decide) K

example (K : ℕ) : 1/2 ∉ values 5 K := half_omitted (by decide) K
