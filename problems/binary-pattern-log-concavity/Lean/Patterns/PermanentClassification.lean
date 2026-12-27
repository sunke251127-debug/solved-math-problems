import Patterns.PermanentLine

/-!
# Every permanent failure comes from the explicit list

Fix the center before letting the weight grow. No upper bound
on its score is assumed. Along the entire axis each listed
failure starts at a single algebraic contact and never ends.
-/

noncomputable section
namespace Patterns.Weighted.Permanent
open Axis Joint Filter Set

variable {P K J : ℕ} {c : Center}

theorem Listed.eventually (h : Listed P K c) :
    ∀ᶠ z : ℝ in atTop, fails P K c z := by
  obtain ⟨t,ht⟩ := h.crossing
  exact (eventually_gt_atTop t).mono ht.right

theorem frequent_iff (hp : 1 ≤ P) (hj : firstOddAtLeast K ≤ P) :
    (∃ᶠ z : ℝ in atTop, fails P K c z) ↔ Listed P K c := by
  refine ⟨fun h => ?_,fun h => h.eventually.frequently⟩
  exact of_possible ((Space.permanent hp).mp h).1 hj (Space.required hp hj h)

theorem permanent_iff (hp : 1 ≤ P) (hj : firstOddAtLeast K ≤ P) :
    (∀ᶠ z : ℝ in atTop, fails P K c z) ↔ Listed P K c :=
  ⟨fun h => (frequent_iff hp hj).mp h.frequently,Listed.eventually⟩

theorem crossing_iff (hp : 1 ≤ P) (hj : firstOddAtLeast K ≤ P) :
    (∃ t, Slope.Crossing P K c t) ↔ Listed P K c := by
  refine ⟨?_,Listed.crossing⟩
  rintro ⟨t,ht⟩
  exact (permanent_iff hp hj).mp ((eventually_gt_atTop t).mono ht.right)

theorem exact_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) :
    c ∈ Space.exactSet P K J ↔ c.k ≤ J ∧ Listed P K c := by
  rw [Space.exact_iff hp hk hj,← Space.permanent hp,frequent_iff hp hj]

theorem finite (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) :
    {c | Listed P K c}.Finite := by
  apply (Space.exact_finite P K 14).subset
  intro c hc
  change Listed P K c at hc
  exact (exact_iff hp hk hj).mpr ⟨Nat.le_of_lt_succ hc.scores.2,hc⟩

theorem stable (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P)
    (hJ : 14 ≤ J) :
    ∀ᶠ z : ℝ in atTop, Space.failing P K J z = {c | Listed P K c} := by
  filter_upwards [Space.stable hp hk hj J] with z he
  rw [he]
  ext c
  rw [exact_iff hp hk hj,mem_setOf_eq]
  exact ⟨And.right,fun h => ⟨(Nat.le_of_lt_succ h.scores.2).trans hJ,h⟩⟩

theorem outside (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) (J : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center, c.fits P K → c.k ≤ J → 0 < c.row z c.k →
      ¬Listed P K c → reference P K z < c.gap z := by
  filter_upwards [Space.strict_outside hp hk hj J] with z h c hc hi hb hn
  exact h c hc hi hb fun he => hn ((exact_iff hp hk hj).mp he).2

end Patterns.Weighted.Permanent
