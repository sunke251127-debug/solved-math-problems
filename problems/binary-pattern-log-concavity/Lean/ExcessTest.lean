import Patterns.ExcessTransfer

/-!
Examples for literal counts with arbitrary weights. The last example
lists exactly what still needs a high-score estimate at p = 1.
-/

noncomputable section
open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Excess Filter
open scoped Topology

example (M : ℕ) : ∃ N : ℕ, ∀ c : Center, c.p=1 → N ≤ c.k → excess c ≤ M →
    ∀ z : ℝ, 0 < z → loss c z < 67/100 :=
  absolute M (by norm_num)

example (M : ℕ) : ∃ N : ℕ, ∀ c : Center, c.p=1 → edge c=true → N ≤ c.k →
    excess c ≤ M → ∀ z : ℝ, 0 < z → loss c z < 3/10 :=
  cutoff M (by norm_num [HermiteRate.peak])

example (K : ℕ) : ∃ (c : ℕ → Center) (z : ℕ → ℝ),
    (∀ i, (c i).fits 1 K ∧ (c i).p=1 ∧ edge (c i)=true ∧ excess (c i)=10 ∧
      z i=((c i).k:ℝ)^2 ∧ 0 < (c i).row (z i) (c i).k) ∧
    Tendsto (fun i => (c i).k) atTop atTop ∧ Tendsto z atTop atTop ∧
    Tendsto (fun i => loss (c i) (z i)) atTop (𝓝 (40/147)) :=
  Excess.sharp (e:=true) (m:=10) rfl K

example {c : ℕ → Center} {z : ℕ → ℝ} {M : ℕ}
    (hk : Tendsto (fun i => (c i).k) atTop atTop)
    (hp : ∀ i, (c i).p=1) (hz : ∀ i, 0 < z i) (he : ∀ i, edge (c i)=false)
    (hm : ∀ i, excess (c i) ≤ M) :
    Tendsto (fun i => loss (c i) (z i)) atTop (𝓝 (2/3)) ↔
      (∀ᶠ i in atTop, excess (c i)=3 ∨ excess (c i)=5) ∧
      Tendsto (fun i => ((c i).k:ℝ)/z i) atTop (𝓝 0) :=
  band_iff hk hp hz he hm

example {K : ℕ} (h : Recovery.Estimate 2 K) :
    Recovery.Estimate 1 K ↔ Growing K :=
  estimate_iff h
