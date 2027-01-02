import Patterns.LongPatternFlat

/-!
# Uniformly shorten a weak competitor in its own column

If the column fails at one weight, a fixed failing observation
beats its entire tail nearby. If it passes, only the base weight
can still contribute long ties. Such a tie is eventually absent
or the entire tail is constant.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Axis Joint LocalAxis Turning Set Filter Topology

def Shortens (P K : ℕ) (c : Center) (N : ℕ) (z : ℝ) :=
  ∀ n : ℕ, N < n → 0 < counts c z n c.k → trial c z n ≤ reference P K z →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ 0 < counts c z m c.k ∧
      (trial c z m < trial c z n ∨
        trial c z m = trial c z n ∧ trial c z n = reference P K z ∧ Flat P K c z)

variable {P K M N : ℕ} {c : Center} {z t : ℝ}

theorem Shortens.mono (h : Shortens P K c M z) (hl : M ≤ N) : Shortens P K c N z := by
  intro n hn hi hg
  obtain ⟨m,hm,hm',hb,he⟩ := h n (hl.trans_lt hn) hi hg
  exact ⟨m,hm,hm'.trans hl,hb,he⟩

theorem at_pass (ht : 0 < t) (hv : ColumnPass P K c t) :
    ∃ N, Shortens P K c N t := by
  rcases flat_or_ne P K c ht with h|h
  · obtain ⟨m,⟨hi,he⟩,hm⟩ := (h.and (eventually_gt_atTop 0)).exists
    refine ⟨m,?_⟩
    intro n hn hb hg
    have hh := hg.antisymm (hv n (by omega) hb)
    exact ⟨m,hm,le_rfl,hi,.inr ⟨he.trans hh.symm,hh,h⟩⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  exact ⟨N,fun n hn hi hg => (hN n hn.le (hg.antisymm (hv n (by omega) hi))).elim⟩

theorem near_pass (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 1 ≤ t) (hc : c.fits P K)
    (ht' : t ∈ cap P K) (hv : ColumnPass P K c t) :
    ∃ N, ∀ᶠ z in 𝓝 t, z ∈ cap P K → Shortens P K c N z := by
  obtain ⟨M,hM⟩ := at_pass (zero_lt_one.trans_le ht) hv
  obtain ⟨N,hN⟩ := Joint.rectangle
    (p:=fun z n => z ∈ cap P K → z ≠ t → reference P K z < trial c z n)
    (strict_column_of_pass hp hk ht ht' hv hc)
  refine ⟨max M N,?_⟩
  filter_upwards [hN] with z hz hm
  by_cases he : z = t
  · exact he.symm ▸ hM.mono (le_max_left _ N)
  intro n hn _ hg
  exact (hg.not_gt (hz n (by omega) hm he)).elim

theorem near_failure (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t) (hc : c.fits P K)
    (hv : ¬ColumnPass P K c t) :
    ∃ N, ∀ᶠ z in 𝓝 t, Shortens P K c N z := by
  unfold ColumnPass at hv
  push Not at hv
  obtain ⟨m,hm,hi,he⟩ := hv
  obtain ⟨N,hN⟩ := longer_lose hp hk ht (resize c m hm) hi he
    (Set.finite_singleton c) (by simpa using hc)
  refine ⟨max m N,?_⟩
  filter_upwards [hN] with z hz n hn _ _
  exact ⟨m,hm,le_max_left _ _,hz.1,.inl (hz.2.2 n (by omega) c rfl).2⟩

theorem near_column (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : t ∈ cap P K) (hc : c.fits P K) :
    ∃ N, ∀ᶠ z in 𝓝 t, z ∈ cap P K → Shortens P K c N z := by
  rcases le_or_gt 1 t with he|he
  · by_cases hv : ColumnPass P K c t
    · exact near_pass hp hk he hc ht hv
    obtain ⟨N,hN⟩ := near_failure hp hk (zero_lt_one.trans_le he) hc hv
    exact ⟨N,hN.mono fun _ hh _ => hh⟩
  refine ⟨0,?_⟩
  filter_upwards [gt_mem_nhds he] with z hz hm n hn hi hg
  exact (hg.not_gt (unit_strict hp hk ⟨hm.1,hz.le⟩ (resize c n hn) hc hi)).elim

end Patterns.Weighted.LongPattern
