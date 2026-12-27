import Patterns.UniformSearch

/-!
# Uniform counts and tuples with unbounded pattern lengths

Count each orientation and split. A single bound works for all
activities, even for optimizers among unrestricted scores whose actual
score happens to be at most J.
-/

noncomputable section
namespace Patterns.Weighted.Uniform
open Axis Joint LocalAxis LastShift IntegerSearch Set

variable {P K J : ℕ} {z y : ℝ}

theorem search_count (P K J : ℕ) (z : ℝ) :
    (IntegerSearch.table P K J (bound P K J) z).card ≤ comparisons J (bound P K J) :=
  table_count P K J _ z

theorem total (hP : 1 ≤ P) (hK : 1 ≤ K) (hz : 0 ≤ z)
    (he : y ≤ reference P K z) (hy : y ∈ lowerBounds (LongPattern.scores P K J z)) :
    (attaining P K J z y).Finite ∧
      (attaining P K J z y).ncard ≤ budget J (bound P K J) := by
  refine total_of_cover hP hK hz he hy ?_
  rintro c ⟨hc,hi,hb,hg⟩
  have hp := below hP hK hz hc hi hb (hg.le.trans he)
  exact mem_iUnion₂.mpr ⟨resize c 1 le_rfl,⟨hc,hi,hp,rfl⟩,rfl,hb,hg⟩

theorem band_count (hP : 1 ≤ P) (hK : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (hy : IsGLB (LongPattern.scores P K J z) y) :
    (attaining P K J z y).Finite ∧
      (attaining P K J z y).ncard ≤ budget J (bound P K J) := by
  refine Uniform.total hP hK hz ?_ hy.1
  by_contra! h
  obtain ⟨x,hx,he⟩ := LongPattern.sharp hP hK hj hz h
  exact he.not_ge (hy.1 hx)

theorem global_count (hP : 1 ≤ P) (hK : 1 ≤ K) (J : ℕ) (hz : 0 ≤ z) :
    let S := {c : Center | c.k ≤ J ∧ optimizer P K c z}
    S.Finite ∧ S.ncard ≤ budget J (bound P K J) := by
  let S := {c : Center | c.k ≤ J ∧ optimizer P K c z}
  rcases S.eq_empty_or_nonempty with h|⟨c,hc⟩
  · change S.Finite ∧ S.ncard ≤ _
    simp [h]
  have h := hc.2
  have hy : c.gap z ∈ lowerBounds (LongPattern.scores P K J z) := by
    rintro _ ⟨d,hd,_,hi,rfl⟩
    exact h.2.2.2 ⟨d,hd,hi,rfl⟩
  have he : S ⊆ attaining P K J z (c.gap z) := by
    rintro d ⟨hi,hd⟩
    exact ⟨hd.1,hi,hd.2.1,hd.2.2.unique h.2.2⟩
  obtain ⟨hf,hb⟩ := Uniform.total hP hK hz (optimizer_le hP hK hz h) hy
  exact ⟨hf.subset he,(ncard_le_ncard he hf).trans hb⟩

theorem score_diverges (hP : 1 ≤ P) (hK : 1 ≤ K)
    {c : ℕ → Center} {w : ℕ → ℝ}
    (hc : ∀ i, (c i).fits P K) (hz : ∀ i, 0 ≤ w i)
    (hb : ∀ i, 0 < (c i).row (w i) (c i).k)
    (he : ∀ i, (c i).gap (w i) ≤ reference P K (w i))
    (hp : Filter.Tendsto (fun i => (c i).p) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun i => (c i).k) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro J
  filter_upwards [Filter.tendsto_atTop.1 hp (bound P K J)] with i hi
  exact le_of_not_gt fun h => hi.not_gt (below hP hK (hz i) (hc i) h.le (hb i) (he i))

end Patterns.Weighted.Uniform
