import Patterns.ScoreThreeStrict
import Patterns.ScoreTwoOptimal
import Patterns.LongPatternScores

/-!
# Exact validity for the band ending at score three

The first-order cap is necessary for the full problem. It is also
sufficient for all scores through three. At the endpoints the
restricted infimum is sharp and has no finite minimizer.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open Axis LongPattern Set Joint

variable {P K : ℕ} {z u : ℝ} {c : Center}

theorem four_le (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : z ∈ cap P K) (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (h : c.gap z ≤ reference P K z) : 4 ≤ c.k := by
  have hl := ScoreTwo.score_ge_three hp hk hz.1 hc hi h
  by_contra! ht
  exact h.not_gt (strict hp hk hz hc hi (by omega))

theorem through_three (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : z ∈ cap P K)
    (hc : c.fits P K) (hr : c.k ≤ 3) (hi : 0 < c.row z c.k) :
    reference P K z < c.gap z := by
  exact lt_of_not_ge fun h => (show c.k < 4 by omega).not_ge (four_le hp hk hz hc hi h)

theorem first_le (hk : 1 ≤ K) (hu : K ≤ 3) : firstOddAtLeast K ≤ 3 := by
  interval_cases K <;> decide

theorem exact_window (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 3) :
    window P K 3 = cap P K := by
  have hj := first_le hk hu
  refine Subset.antisymm (window_cap hp hk hj) ?_
  intro z hz
  exact (window_iff hp hk hj hz.1).mpr fun _ hc hr hi =>
    (through_three hp hk hz hc hr hi).le

theorem no_minimum (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : z ∈ cap P K) :
    reference P K z ∉ scores P K 3 z := by
  rintro ⟨c,hc,hr,hi,he⟩
  exact (through_three hp hk hz hc hr hi).ne he

theorem lower_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : z ∈ cap P K) :
    u ∈ lowerBounds (values P K z) ↔
      u ≤ reference P K z ∧ u ∈ lowerBounds (values P (max 4 K) z) := by
  constructor
  · intro h
    refine ⟨((ScoreTwo.lower_iff hp hk hz.1).mp h).1,?_⟩
    rintro _ ⟨c,hc,hi,rfl⟩
    exact h ⟨c,⟨hc.1,(le_max_right _ _).trans hc.2⟩,hi,rfl⟩
  rintro ⟨hl,hu⟩ _ ⟨c,hc,hi,rfl⟩
  by_cases h : c.k ≤ 3
  · exact hl.trans (through_three hp hk hz hc h hi).le
  exact hu ⟨c,⟨hc.1,max_le (by omega) hc.2⟩,hi,rfl⟩

theorem glb (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : z ∈ cap P K)
    (h : IsGLB (values P (max 4 K) z) u) :
    IsGLB (values P K z) (min (reference P K z) u) := by
  refine ⟨(lower_iff hp hk hz).mpr ⟨min_le_left _ _,
    fun _ hx => (min_le_right _ _).trans (h.1 hx)⟩,?_⟩
  intro b hb
  obtain ⟨hl,hu⟩ := (lower_iff hp hk hz).mp hb
  exact le_min hl (h.2 hu)

theorem valid_test (hp : 1 ≤ P) (hk : 1 ≤ K) :
    z ∈ valid P K ↔ z ∈ cap P K ∧
      reference P K z ∈ lowerBounds (values P (max 4 K) z) := by
  constructor
  · intro h
    have hz := valid_subset_cap hp hk h
    exact ⟨hz,((lower_iff hp hk hz).mp h.2.1).2⟩
  rintro ⟨hz,h⟩
  exact (valid_iff hp hk hz.1).mpr fun c hc hi =>
    (lower_iff hp hk hz).mpr ⟨le_rfl,h⟩ ⟨c,hc,hi,rfl⟩

theorem contact_score (hp : 1 ≤ P) (hk : 1 ≤ K) (hv : z ∈ valid P K)
    (he : contact P K c z) : 4 ≤ c.k :=
  four_le hp hk (valid_subset_cap hp hk hv) he.1 he.2.1 he.2.2.le

theorem optimizer_score (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : z ∈ cap P K)
    (ho : optimizer P K c z) : 4 ≤ c.k :=
  four_le hp hk hz ho.1 ho.2.1 ((lower_iff hp hk hz).mp ho.2.2.2).1

end Patterns.Weighted.ScoreThree
