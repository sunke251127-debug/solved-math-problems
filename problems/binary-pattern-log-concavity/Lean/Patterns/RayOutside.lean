import Patterns.RayWinners

/-!
# Finite tables a positive distance beyond a first-order root

At every failure there is a finite minimizing word, and a common
length bound works in a neighborhood. Use compactness on a finite
interval of failures, then add the final ray.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint LongPattern LastShift CriticalOrder Filter Topology Set

variable {P K J N : ℕ} {c : Center} {z t : ℝ}

theorem records_of_best (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (h : bandBest P K J c z) (hn : c.n ≤ N) :
    Records P K J N z := by
  obtain ⟨hi,hf,hb,hl⟩ := h
  have he : c.gap z ≤ reference P K z := by
    by_contra! h'
    obtain ⟨x,hx,hh⟩ := LongPattern.sharp hp hk hj hz h'
    exact hh.not_ge (hl.2 hx)
  have hc : c ∈ list P K J N := ⟨bounded_test c hp hk hf hn hb he,hi⟩
  refine ⟨c.gap z,hl.isGLB,.inr ⟨c,⟨hc,hb⟩,rfl⟩,?_⟩
  rintro _ (rfl|⟨d,⟨hd,hs⟩,rfl⟩)
  · exact he
  exact hl.2 ⟨d,hd.1.1,hd.2,hs,rfl⟩

theorem near_record (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (hv : t ∉ LongPattern.window P K J) :
    ∃ N, ∀ᶠ z in 𝓝 t, Records P K J N z := by
  obtain ⟨N,hN⟩ := finite_on_failure hp hk hj ht hv
  refine ⟨N,?_⟩
  filter_upwards [hN,lt_mem_nhds ht] with z he hz
  obtain ⟨d,hd,hh⟩ := he
  exact records_of_best hp hk hj (le_of_lt hz) hh hd.1.2.1

theorem on_failure (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    {S : Set ℝ} (hs : IsCompact S) (hh : ∀ t ∈ S, 0 < t ∧ t ∉ LongPattern.window P K J) :
    ∃ N, ∀ z ∈ S, Records P K J N z := by
  let A (n : ℕ) := {z | Records P K J n z}
  have hm : Monotone A := fun _ _ hl _ h => Records.mono h hl
  have he : S ⊆ ⋃ n, interior (A n) := by
    intro t ht
    obtain ⟨n,hn⟩ := near_record hp hk hj (hh t ht).1 (hh t ht).2
    exact mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr hn⟩
  have hd : Directed (· ⊆ ·) (fun n => interior (A n)) :=
    fun m n => ⟨max m n,interior_mono (hm (le_max_left _ _)),
      interior_mono (hm (le_max_right _ _))⟩
  obtain ⟨n,hn⟩ := hs.elim_directed_cover _ (fun _ => isOpen_interior) he hd
  exact ⟨n,fun z hz => show z ∈ A n from interior_subset (hn hz)⟩

theorem beyond (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (hr : firstCoeff P (firstOddAtLeast K) t = 0)
    {a : ℝ} (ha : t < a) : ∃ N, ∀ z ≥ a, Records P K J N z := by
  obtain ⟨M,hM⟩ := eventually_complete hp hk hj
  obtain ⟨U,hU⟩ := eventually_atTop.mp hM
  have hh := window_cap hp hk hj
  rw [cap_eq hp hk ht hr] at hh
  obtain ⟨N,hN⟩ := on_failure hp hk hj (isCompact_Icc (a:=a) (b:=U))
    (fun _ h => ⟨(ht.trans ha).trans_le h.1,fun hv => ha.not_ge (h.1.trans (hh hv).2)⟩)
  refine ⟨max N M,?_⟩
  intro z hz
  rcases le_total z U with hu|hu
  · exact (hN z ⟨hz,hu⟩).mono (le_max_left _ _)
  exact (records (hU z hu)).mono (le_max_right _ _)

end Patterns.Weighted.Ray
