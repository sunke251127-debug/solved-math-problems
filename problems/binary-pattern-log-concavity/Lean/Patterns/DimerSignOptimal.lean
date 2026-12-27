import Patterns.DimerSignHigh
import Patterns.HermiteRateSequences

/-!
# All high-score sequences attaining a boundary constant

The finite runner-up estimate forces every convergent
maximizing sequence into a finite set of excesses.
Only the resulting scale criterion needs the fixed-excess
calculation. The positive weights are otherwise arbitrary.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset Axis Filter Topology

variable {c : ℕ → Center} {z : ℕ → ℝ} {e : Bool}

theorem bounded_of_eventually {m : ℕ → ℕ} {M : ℕ} (hm : ∀ᶠ i in atTop, m i ≤ M) :
    ∃ B, ∀ i, m i ≤ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  refine ⟨max M ((range N).sup m),?_⟩
  intro i
  rcases lt_or_ge i N with h|h
  · exact (le_sup (f:=m) (mem_range.mpr h)).trans (le_max_right _ _)
  exact (hN _ h).trans (le_max_left _ _)

theorem optimal_iff (hk : Tendsto (fun i => (c i).k) atTop atTop)
    (hp : ∀ i, (c i).p=1) (hz : ∀ i, 0 < z i) (he : ∀ i, Excess.edge (c i)=e) :
    Tendsto (fun i => Excess.loss (c i) (z i)) atTop (𝓝 (HermiteRate.peak e)) ↔
      (∀ᶠ i in atTop, HermiteRate.special e (Excess.excess (c i))) ∧
      Tendsto (fun i => ((c i).k:ℝ)/z i) atTop (𝓝 0) := by
  by_cases hs : ∀ᶠ i in atTop, HermiteRate.special e (Excess.excess (c i))
  · obtain ⟨M,hM⟩ := bounded_of_eventually
      (m:=fun i => Excess.excess (c i)) (hs.mono fun _ h => HermiteRate.special_small h)
    exact Excess.band_iff hk hp hz he hM
  exact ⟨fun h => (hs (near_peak hk hp hz he h)).elim,fun h => (hs h.1).elim⟩

end Patterns.Weighted.DimerSign
