import Patterns.ScoreTwoCutoffs
import Patterns.JointOptimal
import Patterns.JointFirst

/-!
# Shortest failures and optimizing words at the first cutoffs

At P = 1, the cutoffs two and three select exactly the same
observations for every nonnegative activity, including all ties.
The two infimum values can still be different at low activity.
-/

noncomputable section
namespace Patterns.Weighted.ScoreTwo
open Axis FiniteAxis Joint Low

variable {P K N : ℕ} {z v : ℝ} {c : Center}

theorem optimizer_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    optimizer P K c z ↔ optimizer P (max 3 K) c z ∧ c.gap z ≤ reference P K z := by
  constructor
  · rintro ⟨hc,hi,_,hm⟩
    obtain ⟨hr,h⟩ := (lower_iff hp hk hz).mp hm
    have ht := fits_three hp hk hz hc hi hr
    exact ⟨⟨ht,hi,⟨c,ht,hi,rfl⟩,h⟩,hr⟩
  rintro ⟨⟨hc,hi,_,hm⟩,hr⟩
  have ht := (weak_iff hp hk hz hi hr).mpr hc
  exact ⟨ht,hi,⟨c,ht,hi,rfl⟩,(lower_iff hp hk hz).mpr ⟨hr,hm⟩⟩

theorem optimizer_score (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (ho : optimizer P K c z) : 3 ≤ c.k :=
  (le_max_left _ _).trans ((optimizer_iff hp hk hz).mp ho).1.1.2

theorem glb_two (hp : 1 ≤ P) (hz : 0 ≤ z) (h : IsGLB (values P 3 z) v) :
    IsGLB (values P 2 z) (min (scale 1 2) v) := by
  have hl := ((lower_iff hp (by decide : 1 ≤ 3) hz).mp h.1).1
  have ho : v ≤ oddGap 3 (z/(P:ℝ)^2) :=
    hl.trans (le_odd hp (by decide) hz le_rfl le_rfl (by decide))
  have hh := glb hp (by decide : 1 ≤ 2) hz (v:=v) h
  rw [reference,show firstOddAtLeast 2 = 3 by decide,min_assoc,min_eq_right ho] at hh
  exact hh

private theorem high (h : 1 < z) : reference 1 2 z = reference 1 3 z :=
  shared_from 1 (by norm_num; linarith)

theorem shortest_failure (hz : 0 ≤ z) : fails 1 2 c z ↔ fails 1 3 c z := by
  rcases le_or_gt z 1 with h|h
  · have hf (k : ℕ) (hk : 1 ≤ k) : ¬fails 1 k c z :=
      fun f => f.2.2.not_ge (unit_strict (by decide) hk ⟨hz,h⟩ c f.1 f.2.1).le
    exact iff_of_false (hf 2 (by decide)) (hf 3 (by decide))
  exact same_failure (by decide) hz (high h)

theorem shortest_first (hz : 0 ≤ z) : firstFails 1 2 c z ↔ firstFails 1 3 c z := by
  simp only [firstFails,shortest_failure hz]

theorem shortest_table (hz : 0 ≤ z) :
    boundedFailure 1 2 N z ↔ boundedFailure 1 3 N z := by
  simp only [boundedFailure,shortest_failure hz]

theorem shortest_contact (hz : 0 ≤ z) : contact 1 2 c z ↔ contact 1 3 c z := by
  rcases le_or_gt z 1 with h|h
  · have hf (k : ℕ) (hk : 1 ≤ k) : ¬contact 1 k c z :=
      fun f => (unit_strict (by decide) hk ⟨hz,h⟩ c f.1 f.2.1).ne f.2.2.symm
    exact iff_of_false (hf 2 (by decide)) (hf 3 (by decide))
  constructor
  · rintro ⟨hc,hi,he⟩
    exact ⟨fits_three (by decide) (by decide) hz hc hi he.le,hi,he.trans (high h)⟩
  rintro ⟨hc,hi,he⟩
  exact ⟨⟨hc.1,le_trans (by decide : 2 ≤ 3) hc.2⟩,hi,he.trans (high h).symm⟩

theorem shortest_optimizer (hz : 0 ≤ z) : optimizer 1 2 c z ↔ optimizer 1 3 c z := by
  rw [optimizer_iff (by decide) (by decide : 1 ≤ 2) hz]
  refine and_iff_left_of_imp ?_
  intro ho
  obtain ⟨h, _⟩ := (lower_iff (by decide) (by decide : 1 ≤ 3) hz).mp ho.2.2.2
  rcases le_or_gt z 1 with hu|hu
  · exact False.elim (h.not_gt (unit_strict (by decide) (by decide) ⟨hz,hu⟩ c ho.1 ho.2.1))
  exact h.trans_eq (high hu).symm

end Patterns.Weighted.ScoreTwo
