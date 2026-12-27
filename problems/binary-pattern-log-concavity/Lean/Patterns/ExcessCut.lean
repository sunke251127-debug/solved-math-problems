import Patterns.ExcessBounded

/-!
# Uniformity over every positive weight

For each fixed upper bound on excess, a single score cutoff
works for the entire positive half-line. Thus any persistent
violation of the asymptotic bound forces excess to diverge.
No rate condition on the weight is required.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Axis Filter Topology

variable {c : ℕ → Center} {z : ℕ → ℝ} {e : Bool} {b : ℝ}

theorem cutoff (M : ℕ) (hb : HermiteRate.peak e < b) :
    ∃ N : ℕ, ∀ c : Center, c.p=1 → edge c=e → N ≤ c.k → excess c ≤ M →
      ∀ z : ℝ, 0 < z → loss c z < b := by
  by_contra hh
  have h (i : ℕ) : ∃ (c : Center) (z : ℝ), c.p=1 ∧ edge c=e ∧ i ≤ c.k ∧
      excess c ≤ M ∧ 0 < z ∧ ¬loss c z < b := by
    by_contra hn
    apply hh
    refine ⟨i,?_⟩
    intro c hc he hi hm z hz
    exact Classical.byContradiction fun hu => hn ⟨c,z,hc,he,hi,hm,hz,hu⟩
  choose c z h using h
  have hk : Tendsto (fun i => (c i).k) atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => i) (fun i => (h i).2.2.1) tendsto_id
  obtain ⟨i,hi⟩ := (band (z:=z) hk (fun i => (h i).1) (fun i => (h i).2.2.2.2.1)
    (fun i => (h i).2.1) (fun i => (h i).2.2.2.1) hb).exists
  exact (h i).2.2.2.2.2 hi

theorem absolute (M : ℕ) (hb : 2/3 < b) :
    ∃ N : ℕ, ∀ c : Center, c.p=1 → N ≤ c.k → excess c ≤ M →
      ∀ z : ℝ, 0 < z → loss c z < b := by
  obtain ⟨N,hN⟩ := cutoff (e:=false) M hb
  obtain ⟨L,hL⟩ := cutoff (e:=true) M (lt_trans (by norm_num [HermiteRate.peak]) hb)
  refine ⟨max N L,?_⟩
  intro c hc hk
  cases he : edge c
  · exact hN c hc he ((le_max_left _ _).trans hk)
  exact hL c hc he ((le_max_right _ _).trans hk)

theorem diverges (hk : Tendsto (fun i => (c i).k) atTop atTop)
    (hp : ∀ i, (c i).p=1) (hz : ∀ᶠ i in atTop, 0 < z i)
    (hb : 2/3 < b) (he : ∀ i, b ≤ loss (c i) (z i)) :
    Tendsto (fun i => excess (c i)) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨N,hN⟩ := absolute M hb
  filter_upwards [hk.eventually (eventually_ge_atTop N),hz] with i hi hu
  exact le_of_not_gt fun h => (he i).not_gt (hN _ (hp i) hi h.le _ hu)

end Patterns.Weighted.Excess
