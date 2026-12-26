import Patterns.ScoreThreeSamples

/-!
All four directions, the endpoint convention, isolated lengths,
the full-reference test and exact examples near the endpoint.
-/

open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Joint
open Patterns.Weighted.ScoreThree Patterns.Weighted.LongPattern

variable {P K n : ℕ} {z t : ℝ} {c : Center}

example : window 100 3 3 = Set.Ici 0 :=
  unbounded (by decide) (by decide) (by decide) (Or.inr (by decide))

example : window 1 1 3 = Set.Ici 0 :=
  unbounded le_rfl le_rfl (by decide) (Or.inl rfl)

example : (4:ℝ) ∈ window 1 2 3 := by
  rw [exact_window le_rfl (by decide) (by decide)]
  exact ⟨by norm_num, (small_iff (by norm_num : (0:ℝ) ≤ 4)).mpr (by norm_num [small])⟩

example : (46:ℝ) ∉ valid 2 2 := by
  intro h
  have hl := valid_subset_cap (by decide) (by decide) h
  have hm := (double_iff (by norm_num : (0:ℝ) ≤ 46)).mp hl.2
  norm_num [double] at hm

example (hp : 1 ≤ P) (hk : 1 ≤ K) (hv : z ∈ valid P K) (hf : contact P K c z) :
    4 ≤ c.k := contact_score hp hk hv hf

example (hp : 1 ≤ P) (hk : 1 ≤ K) (he : c.k ≤ 3)
    (hb : c.base ≠ c.start) (hz : 0 ≤ z) : ¬fails P K c z := by
  intro h
  obtain ⟨_,_,_,h'|h'|h'⟩ := eligible_iff.mp ((possible hp hk he).mp ⟨z,hz,h⟩)
  all_goals exact hb (h'.2.1.trans h'.2.2.1.symm)

example : ∃! t, Threshold 1 2 FiniteAxis.eight t :=
  Eligible.threshold (eligible_iff.mpr (by decide))

example (h : 0 < t) (he : firstCoeff 2 3 t = 0) :
    45695533723655195861/10^18 < t ∧ t < 45695533723655195862/10^18 :=
  double_enclosure h he

example (h : 0 < t) (he : firstCoeff 1 3 t = 0) :
    Filter.Tendsto (Track.cut (d := .desc) rfl) Filter.atTop (nhds t) :=
  Track.cut_limit _ h he

example (i : ℕ) :
    failureAt 2 3 n (Track.cut (d := .longer) rfl i) ↔ 18+i < n := by
  simpa only [Track.word,Track.center,Track.origin,Track.offset,← Nat.add_assoc] using
    Track.first_at_cut (d := .longer) rfl (Or.inr rfl) i n

example : failureAt 1 2 27 5 := (at_five (Or.inl rfl) _).mpr le_rfl

example : ¬failureAt 2 3 156 50 := (at_fifty (Or.inr rfl) _).not.mpr (by decide)

example : ¬failureAt 1 3 19766416387819171187 (4413436023838113249/10^18) :=
  (just_above_one (Or.inr rfl) _).not.mpr (by decide)

example : failureAt 2 2 9788372796582397401210 (45695533723655195862/10^18) :=
  (just_above_two (Or.inl rfl) _).mpr le_rfl

example : FiniteAxis.Universal ↔
    ∀ M, ∃ N ≥ M, ∀ p ∈ FiniteAxis.parameters M, ¬reduced p.1 p.2 M N M :=
  reduced_universal
