import Patterns.LastShiftColumns

/-!
# Uniform bounds on the number of simultaneous optimizers

These statements apply on the whole nonnegative weight axis. The
bound at an individual weight counts all tuples, including splits,
whether the infimum is attained by a finite tuple or only as a limit.
-/

noncomputable section
namespace Patterns.Weighted.LastShift
open Axis Joint LocalAxis LongPattern Set

variable {P K J B : ℕ} {c : Center} {z y U : ℝ}

theorem covering (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hu : z ≤ U)
    (he : y ≤ reference P K z) :
    attaining P K J z y ⊆ ⋃ c ∈ columns P K J (bound J U), fiber c z y := by
  intro c hc
  exact mem_iUnion₂.mpr ⟨_,bound_columns hp hk hz hu he hc,rfl,hc.2.2⟩

theorem total_of_cover (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (he : y ≤ reference P K z) (hy : y ∈ lowerBounds (scores P K J z))
    (hcvr : attaining P K J z y ⊆ ⋃ c ∈ columns P K J B, fiber c z y) :
    (attaining P K J z y).Finite ∧
      (attaining P K J z y).ncard ≤ budget J B := by
  classical
  obtain ⟨hf,hb⟩ := column_count P K J B
  let s := hf.toFinset
  let a (c : Center) : Finset Center :=
    if h : c ∈ columns P K J B then (fiber_count hp hk hz he hy h).1.toFinset else ∅
  have ha (c : Center) (hc : c ∈ columns P K J B) :
      (↑(a c) : Set Center) = fiber c z y := by
    simp [a,hc]
  have ht : attaining P K J z y ⊆ ↑(s.biUnion a) := by
    intro c hc
    obtain ⟨d,hd,hi⟩ := mem_iUnion₂.mp (hcvr hc)
    exact Finset.mem_biUnion.mpr ⟨d,hf.mem_toFinset.mpr hd,show c ∈ (↑(a d) : Set Center)
      from (ha d hd).symm ▸ hi⟩
  have hu' := (s.biUnion a).finite_toSet
  refine ⟨hu'.subset ht,(ncard_le_ncard ht hu').trans ?_⟩
  rw [ncard_coe_finset]
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _c ∈ s, columnBudget J B := by
      apply Finset.sum_le_sum
      intro c hc
      have hh := hf.mem_toFinset.mp hc
      rw [← ncard_coe_finset,ha c hh]
      exact (fiber_count hp hk hz he hy hh).2
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((ncard_eq_toFinset_card _ hf).symm.le.trans hb)

theorem total (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hu : z ≤ U)
    (he : y ≤ reference P K z) (hy : y ∈ lowerBounds (scores P K J z)) :
    (attaining P K J z y).Finite ∧
      (attaining P K J z y).ncard ≤ budget J (bound J U) :=
  total_of_cover hp hk hz he hy (covering hp hk hz hu he)

theorem band_count (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (hu : z ≤ U) (hy : IsGLB (scores P K J z) y) :
    (attaining P K J z y).Finite ∧
      (attaining P K J z y).ncard ≤ budget J (bound J U) := by
  refine total hp hk hz hu ?_ hy.1
  by_contra! h
  obtain ⟨x,hx,he⟩ := sharp hp hk hj hz h
  exact he.not_ge (hy.1 hx)

theorem global_count (hp : 1 ≤ P) (hk : 1 ≤ K) (J : ℕ)
    (hz : 0 ≤ z) (hu : z ≤ U) :
    let S := {c : Center | c.k ≤ J ∧ optimizer P K c z}
    S.Finite ∧ S.ncard ≤ budget J (bound J U) := by
  let S := {c : Center | c.k ≤ J ∧ optimizer P K c z}
  rcases S.eq_empty_or_nonempty with h|⟨c,hc⟩
  · change S.Finite ∧ S.ncard ≤ _
    simp [h]
  have h := hc.2
  have hy : c.gap z ∈ lowerBounds (scores P K J z) := by
    rintro _ ⟨d,hd,_,hi,rfl⟩
    exact h.2.2.2 ⟨d,hd,hi,rfl⟩
  have he : S ⊆ attaining P K J z (c.gap z) := by
    rintro d ⟨hi,hd⟩
    exact ⟨hd.1,hi,hd.2.1,hd.2.2.unique h.2.2⟩
  obtain ⟨hf,hb⟩ := total hp hk hz hu (optimizer_le hp hk hz h) hy
  exact ⟨hf.subset he,(ncard_le_ncard he hf).trans hb⟩

theorem unbounded_scores (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (h : {c : Center | optimizer P K c z}.Infinite) (J : ℕ) :
    ∃ c : Center, optimizer P K c z ∧ J < c.k := by
  by_contra! he
  exact h ((global_count hp hk J hz le_rfl).1.subset fun c hc => ⟨he c hc,hc⟩)

end Patterns.Weighted.LastShift
