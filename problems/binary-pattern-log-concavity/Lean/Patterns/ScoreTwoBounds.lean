import Patterns.ScoreTwoStrict

/-!
# Dropping low scores while preserving the original reference

Taking the lower bounds first avoids any assumption that the
family of finite observations has a real infimum. When a real
infimum exists, a single minimum recovers it after the cutoff.
-/

noncomputable section
namespace Patterns.Weighted.ScoreTwo
open Axis Set

variable {P K : ℕ} {z v : ℝ} {c : Center}

theorem fits_three (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (h : c.gap z ≤ reference P K z) :
    c.fits P (max 3 K) :=
  ⟨hc.1,max_le (score_ge_three hp hk hz hc hi h) hc.2⟩

theorem weak_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hi : 0 < c.row z c.k) (h : c.gap z ≤ reference P K z) :
    c.fits P K ↔ c.fits P (max 3 K) :=
  ⟨fun hc => fits_three hp hk hz hc hi h,
    fun hc => ⟨hc.1,(le_max_right _ _).trans hc.2⟩⟩

theorem lower_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    v ∈ lowerBounds (values P K z) ↔
      v ≤ reference P K z ∧ v ∈ lowerBounds (values P (max 3 K) z) := by
  constructor
  · intro h
    constructor
    · by_contra! hu
      obtain ⟨x,hx,hl⟩ := value_lt hp hk hz hu
      exact hl.not_ge (h hx)
    rintro _ ⟨c,hc,hi,rfl⟩
    exact h ⟨c,⟨hc.1,(le_max_right _ _).trans hc.2⟩,hi,rfl⟩
  rintro ⟨hl,hu⟩ _ ⟨c,hc,hi,rfl⟩
  rcases le_total (c.gap z) (reference P K z) with h|h
  · exact hu ⟨c,fits_three hp hk hz hc hi h,hi,rfl⟩
  exact hl.trans h

theorem bounded_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    BddBelow (values P K z) ↔ BddBelow (values P (max 3 K) z) := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,((lower_iff hp hk hz).mp hv).2⟩
  rintro ⟨v,hv⟩
  exact ⟨min (reference P K z) v,(lower_iff hp hk hz).mpr
    ⟨min_le_left _ _,fun _ hx => (min_le_right _ _).trans (hv hx)⟩⟩

theorem glb (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (h : IsGLB (values P (max 3 K) z) v) :
    IsGLB (values P K z) (min (reference P K z) v) := by
  refine ⟨(lower_iff hp hk hz).mpr ⟨min_le_left _ _,
    fun _ hx => (min_le_right _ _).trans (h.1 hx)⟩,?_⟩
  intro b hb
  obtain ⟨hl,hu⟩ := (lower_iff hp hk hz).mp hb
  exact le_min hl (h.2 hu)

theorem infimum (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hb : BddBelow (values P (max 3 K) z)) :
    sInf (values P K z) = min (reference P K z) (sInf (values P (max 3 K) z)) :=
  (glb hp hk hz (isGLB_csInf (values_nonempty hp (hk.trans (le_max_right _ _)) hz) hb)).csInf_eq
    (values_nonempty hp hk hz)

theorem valid_test (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    z ∈ valid P K ↔ reference P K z ∈ lowerBounds (values P (max 3 K) z) := by
  constructor
  · exact fun h => ((lower_iff hp hk hz).mp h.2.1).2
  intro h
  exact (valid_iff hp hk hz).mpr fun c hc hi =>
    (lower_iff hp hk hz).mpr ⟨le_rfl,h⟩ ⟨c,hc,hi,rfl⟩

end Patterns.Weighted.ScoreTwo
