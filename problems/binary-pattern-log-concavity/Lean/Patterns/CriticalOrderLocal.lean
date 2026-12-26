import Patterns.CriticalOrderSwitching

/-!
# Local hypotheses at a single weight

A high-score bound on a compact interval and improvement at just one
weight give a finite cover on both sides of that weight. In the small
range the improvement follows from the geometric density bound.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern LocalAxis Filter Topology Set

variable {P K : ℕ} {t U : ℝ} {c : Center}

theorem CoverOn.mono {l l' : Filter ℝ} (h : CoverOn P K l) (hl : l' ≤ l) :
    CoverOn P K l' := by
  obtain ⟨s,hs,hf,he⟩ := h
  exact ⟨s,hs,hf,he.filter_mono hl⟩

theorem local_cover (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t) (hu : t < U)
    (hs : ScoreTail P K U) (hi : Separated P K t) : CoverOn P K (𝓝 t) := by
  obtain ⟨n,hn⟩ := (sample_iff hp hk ht).mp hi
  obtain ⟨j,hj⟩ := hs n
  let J := max n j
  let B := max (n+1) (bound J U)
  refine ⟨_,(LastShift.column_count P K J B).1,fun _ h => h.1,?_⟩
  filter_upwards [hn.near hp ht,Ioo_mem_nhds ht hu] with z hz hl d hd
  have h₁ : 1 ≤ z := le_of_not_gt fun hlt =>
    invalid hp hk hd (unit_valid hp hk ⟨hl.1.le,hlt.le⟩)
  rcases le_or_gt d.k J with he|he
  · have hb := LongPattern.below hp hk hl.1.le hl.2.le hd.1 he hd.2.1 hd.2.2.le
    exact ⟨resize d 1 le_rfl,⟨hd.1,he,hb.trans_le (le_max_right _ _),rfl⟩,d.n,d.hn,hd.2.1,le_rfl⟩
  obtain ⟨e,hf,hp',hk',_,hi',hg⟩ := hz.below hp hl.1
  have hh := hj z ⟨h₁,hl.2.le⟩ d hd.1 ((le_max_right _ _).trans_lt he) hd.2.1
  exact ⟨resize e 1 le_rfl,
    ⟨hf,hk'.trans (le_max_left _ _),(Nat.lt_succ_of_le hp').trans_le (le_max_left _ _),rfl⟩,
    e.n,e.hn,hi',(hg.trans_le hh).le⟩

theorem two_sides (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t) (hu : t < U)
    (hc : Target P K c) (hs : ScoreTail P K U) (hi : Improvement P K t) :
    OnFilter (values P K) (𝓝[<] t) ∧
    (¬FiniteFormulas P K t ↔ t ∈ valid P K ∧
      ∃ h : Switches P K c t, ∀ d, contact P K d t → h.Overtakes d) := by
  have he := local_cover hp hk ht hu hs ((separated_iff hp ht).mpr hi)
  exact ⟨global_left hp hk ht (he.mono nhdsWithin_le_nhds),
    global_switching_iff hp hk ht.le hc (he.mono nhdsWithin_le_nhds)⟩

theorem two_sides_small (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t) (hu : t < U)
    (hc : Target P K c) (hs : ScoreTail P K U)
    (hl : 16*t ≤ (max 16 ((P:ℝ)+2))^2) :
    OnFilter (values P K) (𝓝[<] t) ∧
    (¬FiniteFormulas P K t ↔ t ∈ valid P K ∧
      ∃ h : Switches P K c t, ∀ d, contact P K d t → h.Overtakes d) :=
  two_sides hp hk ht hu hc hs ((separated_iff hp ht).mp (separated_small hp K ht hl))

end Patterns.Weighted.CriticalOrder
