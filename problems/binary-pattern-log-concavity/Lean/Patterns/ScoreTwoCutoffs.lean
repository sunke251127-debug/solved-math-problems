import Patterns.ScoreTwoBounds

/-!
# The first three score cutoffs

For a fixed lower pattern bound the validity sets decrease from
cutoff one to three. When cutoffs two and three have the same
reference, even their individual failure tests agree. This covers
the whole non-unit range at P = 1.
-/

noncomputable section
namespace Patterns.Weighted.ScoreTwo
open Axis FiniteAxis Low Set

variable {P K L : ℕ} {z : ℝ} {c : Center}

theorem antitone (hp : 1 ≤ P) (hk : 1 ≤ K) (hkl : K ≤ L) (hl : L ≤ 3) :
    valid P L ⊆ valid P K := by
  intro z hv
  have hz := hv.1
  rw [valid_test hp hk hz,max_eq_left (hkl.trans hl)]
  rw [valid_test hp (hk.trans hkl) hz,max_eq_left hl] at hv
  exact fun _ hx => (monotone hp hk hz le_rfl hkl).trans (hv hx)

theorem shared_reference (P : ℕ) (hz : oddGap 3 (z/(P:ℝ)^2) ≤ scale 1 2) :
    reference P 2 z = reference P 3 z := by
  unfold reference
  rw [show firstOddAtLeast 2 = 3 by decide,show firstOddAtLeast 3 = 3 by decide,
    min_eq_right hz,min_eq_right (hz.trans (show scale 1 2 ≤ scale 1 3 by norm_num [scale]))]

theorem shared_from (P : ℕ) (hx : 3/8 ≤ z/(P:ℝ)^2) :
    reference P 2 z = reference P 3 z := by
  apply shared_reference
  have h : oddGap 3 (3/8) ≤ scale 1 2 := by
    norm_num [oddGap,scale,Switch.loss,Switch.pol]
  rcases hx.eq_or_lt with he|hl
  · rwa [← he]
  exact (oddGap_strict (by decide) (by norm_num) hl).le.trans h

theorem same_test (hp : 1 ≤ P) (hz : 0 ≤ z) (he : reference P 2 z = reference P 3 z) :
    z ∈ valid P 2 ↔ z ∈ valid P 3 := by
  rw [valid_test hp (by decide : 1 ≤ 2) hz,valid_test hp (by decide : 1 ≤ 3) hz,he]
  rfl

theorem same_failure (hp : 1 ≤ P) (hz : 0 ≤ z) (he : reference P 2 z = reference P 3 z) :
    Joint.fails P 2 c z ↔ Joint.fails P 3 c z := by
  constructor
  · rintro ⟨hc,hi,h⟩
    exact ⟨fits_three hp (by decide) hz hc hi h.le,hi,h.trans_eq he⟩
  rintro ⟨hc,hi,h⟩
  exact ⟨⟨hc.1,le_trans (by decide : 2 ≤ 3) hc.2⟩,hi,h.trans_eq he.symm⟩

theorem shortest_equal : valid 1 2 = valid 1 3 := by
  refine Subset.antisymm ?_ (antitone (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
    (by decide : 2 ≤ 3) (by decide))
  intro z hv
  rcases le_or_gt z 1 with h|h
  · exact unit_valid (by decide) (by decide) ⟨hv.1,h⟩
  exact (same_test (by decide) hv.1 (shared_from 1 (by norm_num; linarith))).mp hv

end Patterns.Weighted.ScoreTwo
