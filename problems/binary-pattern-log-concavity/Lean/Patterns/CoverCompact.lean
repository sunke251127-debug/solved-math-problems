import Patterns.CoverSeparation
import Patterns.RayWinners

/-!
# One exceptional column over the whole weight axis

The compact argument can retain the exceptional column or
exclude it. For the latter, all points of the compact set must
be failures. The terminal ray has a common length bound.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint LongPattern LastShift Turning CriticalOrder Filter Topology Set

variable {P K J N : ℕ} {z a : ℝ} {b : Prop}

theorem on_compact (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    {S : Set ℝ} (hs : IsCompact S)
    (hh : ∀ t ∈ S, 1 ≤ t ∧ (t ∈ LongPattern.window P K J → b)) :
    ∃ N, ∀ z ∈ S, Allows P K J N b z := by
  let A (n : ℕ) := {z | Allows P K J n b z}
  have hm : Monotone A := fun _ _ hl _ h => Allows.mono h hl
  have he : S ⊆ ⋃ n, interior (A n) := by
    intro t ht
    obtain ⟨n,hn⟩ := near hp hk hj (hh t ht).1
    refine mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    change ∀ᶠ z in 𝓝 t, Allows P K J n b z
    filter_upwards [hn] with z hz c hc
    exact (hz c hc).imp_right fun h => ⟨(hh t ht).2 h.1,h.2⟩
  have hd : Directed (· ⊆ ·) (fun n => interior (A n)) :=
    fun m n => ⟨max m n,interior_mono (hm (le_max_left _ _)),
      interior_mono (hm (le_max_right _ _))⟩
  obtain ⟨n,hn⟩ := hs.elim_directed_cover _ (fun _ => isOpen_interior) he hd
  exact ⟨n,fun z hz => show z ∈ A n from interior_subset (hn hz)⟩

theorem length_of_table (h : Complete P K J N z) {c : Center}
    (hc : bandBest P K J c z) : c.n ≤ N := by
  obtain ⟨y,hy,_,hs⟩ := h
  obtain ⟨hi,hf,hb,hl⟩ := hc
  have hh := hs (show c ∈ attaining P K J z y from ⟨hf,hi,hb,hl.isGLB.unique hy⟩)
  exact hh.1.2.1

theorem on_ray (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ha : 1 ≤ a) (hh : ∀ z ≥ a, z ∈ LongPattern.window P K J → b) :
    ∃ N, ∀ z ≥ a, Allows P K J N b z := by
  obtain ⟨M,hM⟩ := Ray.eventually_complete hp hk hj
  obtain ⟨U,hU⟩ := eventually_atTop.mp hM
  obtain ⟨N,hN⟩ := on_compact hp hk hj (b:=b) (isCompact_Icc (a:=a) (b:=U))
    (fun z hz => ⟨ha.trans hz.1,hh z hz.1⟩)
  refine ⟨max N M,?_⟩
  intro z hz
  rcases le_total z U with hu|hu
  · exact (hN z ⟨hz,hu⟩).mono (le_max_left _ _)
  exact fun _ hc => .inl ((length_of_table (hU z hu) hc).trans (le_max_right _ _))

theorem one_column (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    ∃ N, ∀ z : ℝ, 0 ≤ z → ∀ c : Center, bandBest P K J c z →
      c.n ≤ N ∨ Target P K c := by
  obtain ⟨N,hN⟩ := on_ray hp hk hj (b:=True) le_rfl (fun _ _ _ => trivial)
  refine ⟨N,?_⟩
  intro z hz c hc
  rcases le_total 1 z with hu|hu
  · exact (hN z hu c hc).imp_right And.right
  have h := hc.2.2.2.isGLB.unique (glb hp hk hj hz)
  exact ((h.le.trans (le_reference hp hk hj hz)).not_gt
    (unit_strict hp hk ⟨hz,hu⟩ c hc.2.1 hc.2.2.1)).elim

end Patterns.Weighted.Cover
