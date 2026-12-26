import Patterns.BulkCases
import Patterns.LocalDip
import Patterns.CriticalOrderLocal

/-!
# Transfer to the validity set and to length switches

The high-score hypothesis now has a single explicit relative error.
LongAlternative and ShortPass remain independent hypotheses.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Weighted Weighted.Axis Weighted.LocalAxis Weighted.Joint Weighted.Turning
open Weighted.CriticalOrder Filter Topology Set

variable {P K J : ℕ} {t U : ℝ}

theorem safety (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hs : ∀ t ∈ valid P K, 1 < t → ∃ J, Tail P K J t)
    (hr : ∀ t ∈ valid P K, Region P K ∨ t ≤ Peak.improved P) : HighSafe P K := by
  intro t hv p _
  rcases le_or_gt t 1 with ht|ht
  · refine ⟨0,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz hb _ _ _ hc
    exact invalid hp hk hc (unit_valid hp hk ⟨hb.1.1,(show z < t from hz).le.trans ht⟩)
  obtain ⟨J,hJ⟩ := hs t hv ht
  refine ⟨J+1,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz hb c _ hi hc
  have he := higher hp hk hJ (hr t hv) (show z ∈ Icc 0 t from
    ⟨hb.1.1,(show z < t from hz).le⟩)
  exact (he c hc.1 hi hc.2.1).not_ge hc.2.2.le

theorem two (hp : 1 ≤ P) (hu : P ≤ 55) (hk : 1 ≤ K)
    (hl : LongAlternative P K) (hc : ShortPass P K)
    (hs : ∀ t ∈ valid P K, 1 < t → ∃ J, Tail P K J t)
    (hr : ∀ t ∈ valid P K, Region P K ∨ t ≤ Peak.improved P) :
    AtMostTwo (valid P K) :=
  LocalAxis.two_intervals hp hu hk hl hc (safety hp hk hs hr)

theorem bounded (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 ≤ t) (hu : t < U)
    (hs : Tail P K J U) (hr : Region P K ∨ U ≤ Peak.improved P) :
    Turning.Bounded P K t := by
  refine ⟨max J (LongPattern.bound J U),?_⟩
  filter_upwards [Ioo_mem_nhdsGT hu] with z hz
  intro c hc
  have hd := locate hp hk hs hr (show z ∈ Icc 0 U from ⟨ht.trans hz.1.le,hz.2.le⟩)
    hc.1 hc.2.1 hc.2.2.le
  exact ⟨hd.2.le.trans (le_max_right _ _),hd.1.trans (le_max_left _ _)⟩

theorem switches {c : Center} (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hc : Target P K c) (ht : 0 ≤ t) (hu : t < U) (hs : Tail P K J U)
    (hr : Region P K ∨ U ≤ Peak.improved P) :
    ¬FiniteFormulas P K t ↔ t ∈ valid P K ∧
      ∃ h : Switches P K c t, ∀ d, contact P K d t → h.Overtakes d :=
  global_switching_iff hp hk ht hc (bounded hp hk ht hu hs hr).cover

end Patterns.Density.Barrier
