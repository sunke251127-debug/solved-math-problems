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

example : eight 6 = 864/5915 := eight_max
example : shape 6 (6/5) < eight (max 6 11) := beats_shapes (by decide) (by norm_num)
example : eight 12 < shape 6 (6/5) := twelve_lt
example : eight 6 ∈ values 6 4 := eight_mem 4

example (P K : ℕ) (h : 2 ≤ P) :
    IsLUB (longValues P K) (cap P) ∧ cap P ∉ longValues P K :=
  ⟨long_lub h K,long_omitted h K⟩

example (K : ℕ) : IsLUB (values 2 K) 4 := by
  rw [← cap_two]
  exact low_lub le_rfl (by decide) K

example (K : ℕ) : cap 3 ∉ values 3 K := low_omitted (by decide) le_rfl K

example (P K : ℕ) (hp : 2 ≤ P) : IsLUB (values P K) (optimum P K) := best_lub hp K

example : optimum 6 6 = 864/5915 := by
  rw [at_optimum (by decide : 6 ≤ 11),max_self,eight_max]

example : optimum 6 11 ∈ values 6 11 :=
  (attained_iff (by decide : 2 ≤ 6) 11).mpr ⟨rfl,le_rfl⟩

example : optimum 6 12 ∉ values 6 12 := by
  intro h
  exact (by decide : ¬ 12 ≤ 11) (((attained_iff (by decide : 2 ≤ 6) 12).mp h).2)

example {c : Axis.Center} (h : c.fits 6 7) :
    normalized c = optimum 6 7 ↔
      c.p=6 ∧ c.base=false ∧ c.start=false ∧ c.k=7 ∧ c.n=2*c.k+3 := by
  rw [best_iff (by decide : 2 ≤ 6) h]
  norm_num [At,max_eq_right (by decide : 6 ≤ 7)]

example (P : ℕ) (h : 3 ≤ P) :
    ∃! u : ℝ, u ∈ Set.Ioo (0:ℝ) 1 ∧
      2*u*deriv (geometric P) u=((P:ℝ)-2)*geometric P u := equation h

example (P : ℕ) (h : 3 ≤ P) :
    4/(P:ℝ)^2 < cap P ∧ cap P < 4/((P:ℝ)-1)^2 :=
  ⟨cap_strict (by omega),cap_upper h⟩

example : cap 7 < cap 6 := cap_decreases (by decide)
