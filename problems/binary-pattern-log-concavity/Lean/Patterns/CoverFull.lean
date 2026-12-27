import Patterns.CoverContinuous
import Patterns.CoverAxis

/-!
# The compact-interval hypothesis suffices for continuity

For continuity there is no need for a single cutoff on the
unbounded axis. The high-score estimate as both variables tend
to infinity is only used to upgrade local bounds to one cutoff.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint LocalAxis Filter Topology Set

variable {P K J : ℕ}

def OnBounded (P K : ℕ) :=
  ∀ U : ℝ, 1 ≤ U → ∃ J ≥ firstOddAtLeast K, ∀ z ∈ Icc 0 U, Reduces P K J z

theorem Global.on_bounded (h : Global P K J) : OnBounded P K :=
  fun _ _ => ⟨_,h.1,fun z hz => h.2 z hz.1⟩

theorem on_bounded_of_rectangles (hp : 1 ≤ P) (hk : 1 ≤ K)
    (h : Rectangles P K) : OnBounded P K := by
  intro U hu
  obtain ⟨B,hB⟩ := h U hu
  refine ⟨max B (firstOddAtLeast K),le_max_right _ _,?_⟩
  intro z hz
  apply of_rectangle hp hk (le_max_right _ _) hz.1 _ (le_max_left B _)
  rcases le_total z 1 with he|he
  · intro c hc hs hh
    exact (hh.not_gt (unit_strict hp hk ⟨hz.1,he⟩ c hc hs)).elim
  exact hB z ⟨he,hz.2⟩

theorem global_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (he : Recovery.Estimate P K) :
    (∃ J, Global P K J) ↔ OnBounded P K := by
  constructor
  · rintro ⟨J,hJ⟩
    exact hJ.on_bounded
  intro h
  obtain ⟨M,_,hM⟩ := final hp hk he
  obtain ⟨U,hU⟩ := eventually_atTop.mp hM
  obtain ⟨J,hj,hJ⟩ := h (max 1 U) (le_max_left _ _)
  refine ⟨max J M,hj.trans (le_max_left _ _),?_⟩
  intro z hz
  rcases le_total z U with hu|hu
  · exact (hJ z ⟨hz,hu.trans (le_max_right _ _)⟩).mono (le_max_left _ _)
  exact (hU z hu).mono (le_max_right _ _)

theorem full_continuous (hp : 1 ≤ P) (hk : 1 ≤ K) (h : OnBounded P K) :
    ContinuousOn (fun z => sInf (values P K z)) (Ici 0) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  obtain ⟨J,hj,hJ⟩ := h (t+1) (by linarith)
  have he := (hJ t ⟨ht', (lt_add_one t).le⟩).value hp hk hj ht'
  change Tendsto (fun z => sInf (values P K z)) (𝓝[Ici 0] t) (𝓝 (sInf (values P K t)))
  rw [he]
  apply (band_continuous hp hk hj t ht).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (lt_add_one t))] with z hz hu
  exact ((hJ z ⟨hz,(show z < t+1 from hu).le⟩).value hp hk hj hz).symm

end Patterns.Weighted.Cover
