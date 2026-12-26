import Patterns.AxisSplits
import Patterns.SecondExamples
import Patterns.SecondCritical

/-!
# Endpoints certified directly from the second correction

Each pair (P, K) uses its own first-order root. The quantifier over
splits is inside the word-length tail. The conclusion about the
greatest valid weight uses all orientations and all scores ≥ K.
-/

namespace Patterns.Weighted.Second
open Axis Filter Family Set

/-- Cases with a strict obstruction at the first root. -/
def negativeCases (P K : ℕ) : Prop :=
  (P = 1 ∧ 10 ≤ K ∧ K ≤ 31) ∨
  (P = 2 ∧ 58 ≤ K ∧ K ≤ 59) ∨
  (P = 3 ∧ 690 ≤ K ∧ K ≤ 691)

/-- Here the critical column alone approaches its limit from above. -/
def positiveCases (P K : ℕ) : Prop :=
  (1 ≤ P ∧ P < firstOddAtLeast K ∧ K ≤ 31 ∧ (1 < P ∨ K ≤ 9)) ∨
  (P = 2 ∧ 2 ≤ K ∧ K ≤ 57) ∨
  (P = 3 ∧ 688 ≤ K ∧ K ≤ 689)

variable {P K : ℕ} {Z : ℝ} (w : Family Z)

theorem negative_sign (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = P)
    (hc : negativeCases P K) (ht : 0 < w.z)
    (he : firstCoeff P (firstOddAtLeast K) w.z = 0) :
    correction w (firstOddAtLeast K) < 0 := by
  have ho := firstOddAtLeast_odd K
  have hl := le_firstOddAtLeast K
  have hu := odd_le_succ K
  rcases hc with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩
  · exact (Bounds.small_sign w hb hs hp (by omega) ho (by omega) ht he).2.mpr (by omega)
  · exact (Bounds.two_sign w hb hs hp (by omega) ho (by omega) ht he).2.mpr (by omega)
  · rw [show firstOddAtLeast K = 691 by omega] at he ⊢
    exact (Bounds.three_sign w hb hs hp ht).2 he

theorem positive_sign (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = P)
    (hc : positiveCases P K) (ht : 0 < w.z)
    (he : firstCoeff P (firstOddAtLeast K) w.z = 0) :
    0 < correction w (firstOddAtLeast K) := by
  have ho := firstOddAtLeast_odd K
  have hl := le_firstOddAtLeast K
  have hu := odd_le_succ K
  rcases hc with ⟨_,hj,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩
  · exact (Bounds.small_sign w hb hs hp hj ho (by omega) ht he).1.mpr (by omega)
  · exact (Bounds.two_sign w hb hs hp (by omega) ho (by omega) ht he).1.mpr (by omega)
  · rw [show firstOddAtLeast K = 689 by omega] at he ⊢
    exact (Bounds.three_sign w hb hs hp ht).1 he

private theorem all_splits {t : ℝ} (hp : 1 ≤ P) (ht : 0 ≤ t) (j : ℕ) (F : ℝ → Prop)
    (h : ∀ᶠ n in atTop, 0 < (shortest P hp t ht).words n j ∧
      F ((shortest P hp t ht).gap false n j)) :
    ∀ᶠ n in atTop, ∀ w : Family t, w.base = true → w.start = true →
      w.a+w.b = P → w.z = t → 0 < w.words n j ∧ F (w.gap false n j) := by
  let v := shortest P hp t ht
  filter_upwards [eventually_ge_atTop 1,h] with n hn hi
  intro w hb hs hl hz
  rw [Axis.words_eq w v hb hs hl hz n hn, Axis.gap_eq w v hb hs hl hz n hn]
  exact hi

/-- In the negative cases the first-order obstruction is strictly
later than the last weight for which the full reference is sharp. -/
theorem strict_endpoint (hc : negativeCases P K) :
    ∃! t : ℝ, 0 < t ∧ firstCoeff P (firstOddAtLeast K) t = 0 ∧
      (∃ b ∈ Ico 1 t, IsGreatest (valid P K) b) ∧
      ∀ᶠ n in atTop, ∀ w : Family t, w.base = true → w.start = true →
        w.a+w.b = P → w.z = t → 0 < w.words n (firstOddAtLeast K) ∧
        w.gap false n (firstOddAtLeast K) < reference P K t := by
  have hl := le_firstOddAtLeast K
  have ho := firstOddAtLeast_odd K
  have hp : 1 ≤ P := by unfold negativeCases at hc; omega
  have hk : 1 ≤ K := by unfold negativeCases at hc; omega
  have hj : P < firstOddAtLeast K := by unfold negativeCases at hc; omega
  obtain ⟨t,⟨ht,he⟩,hu⟩ := (root_iff (j:=firstOddAtLeast K) hp (by omega)).mpr hj
  let v := shortest P hp t ht.le
  have hn := negative_sign v rfl rfl rfl hc ht he
  refine ⟨t, ⟨ht,he,maximum_lt v rfl rfl rfl hk ht he hn,?_⟩,
    fun s h => hu s ⟨h.1,h.2.1⟩⟩
  apply all_splits hp ht.le _ (fun x => x < reference P K t)
  filter_upwards [critical_side v rfl rfl rfl he] with n hn'
  exact ⟨hn'.1,hn'.2.2 hn⟩

/-- The opposite sign only settles the tail in this column. -/
theorem above_endpoint (hc : positiveCases P K) :
    ∃! t : ℝ, 0 < t ∧ firstCoeff P (firstOddAtLeast K) t = 0 ∧
      ∀ᶠ n in atTop, ∀ w : Family t, w.base = true → w.start = true →
        w.a+w.b = P → w.z = t → 0 < w.words n (firstOddAtLeast K) ∧
        reference P K t < w.gap false n (firstOddAtLeast K) := by
  have hl := le_firstOddAtLeast K
  have ho := firstOddAtLeast_odd K
  have hp : 1 ≤ P := by unfold positiveCases at hc; omega
  have hj : P < firstOddAtLeast K := by unfold positiveCases at hc; omega
  obtain ⟨t,⟨ht,he⟩,hu⟩ := (root_iff (j:=firstOddAtLeast K) hp (by omega)).mpr hj
  let v := shortest P hp t ht.le
  have hn := positive_sign v rfl rfl rfl hc ht he
  refine ⟨t, ⟨ht,he,?_⟩, fun s h => hu s ⟨h.1,h.2.1⟩⟩
  apply all_splits hp ht.le _ (fun x => reference P K t < x)
  filter_upwards [critical_side v rfl rfl rfl he] with n hn'
  exact ⟨hn'.1,hn'.2.1 hn⟩

end Patterns.Weighted.Second
