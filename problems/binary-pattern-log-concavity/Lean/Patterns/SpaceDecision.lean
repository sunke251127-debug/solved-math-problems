import Patterns.SpaceScan
import Patterns.SlopeExceptions

/-!
# An exact integer decision for the final ray of any score band

The obstruction bit is true exactly when one and the same finite
observation eventually fails. With j above P the first-order test
already forces this answer. With j≤P the scan checks the two strips.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Axis Joint LongPattern Filter Set

variable {P K J : ℕ}

def obstruction (P K J : ℕ) : Bool :=
  if P < firstOddAtLeast K then true else scan P K J

theorem decides (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    obstruction P K J = true ↔
      ∃ c : Center, c.k ≤ J ∧ ∀ᶠ z : ℝ in atTop, fails P K c z := by
  rw [obstruction]
  split
  · rename_i ht
    obtain ⟨c,hi,he⟩ := Slope.top_failure hp hk ht
    exact iff_of_true rfl ⟨c,hi.trans hj,he⟩
  rename_i ht
  have h := not_lt.mp ht
  rw [scan_iff hp hk h]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨hi,hf⟩ := (exact_iff hp hk h).mp hc
    exact ⟨c,hi,(late hp K c).mono fun _ he => he.mpr hf⟩
  rintro ⟨c,hi,he⟩
  exact ⟨c,(exact_iff hp hk h).mpr ⟨hi,(permanent hp).mp he.frequently⟩⟩

theorem final_window (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    ∀ᶠ z : ℝ in atTop, z ∈ LongPattern.window P K J ↔ obstruction P K J = false := by
  cases he : obstruction P K J with
  | false =>
    have h := (Ray.final_band hp hk hj).resolve_right (fun ht => by
      have hf := (decides hp hk hj).mpr ht
      rw [he] at hf
      contradiction)
    exact h.mono fun _ hz => iff_of_true hz rfl
  | true =>
    obtain ⟨c,hi,hc⟩ := (decides hp hk hj).mp he
    filter_upwards [hc] with z hf
    exact iff_of_false (fun hz => hf.2.2.not_ge (hz.2.1 ⟨c,hf.1,hi,hf.2.1,rfl⟩))
      (by decide)

theorem window_bounded (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    BddAbove (LongPattern.window P K J) ↔ obstruction P K J = true := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨z,hz,he⟩ := ((eventually_gt_atTop u).and (final_window hp hk hj)).exists
    cases h : obstruction P K J with
    | false => exact (hz.not_ge (hu (he.mpr h))).elim
    | true => rfl
  intro h
  obtain ⟨u,hu⟩ := eventually_atTop.mp (final_window hp hk hj)
  refine ⟨u,fun z hz => le_of_not_gt fun ht => ?_⟩
  have he := (hu z ht.le).mp hz
  rw [h] at he
  contradiction

theorem valid_bounded (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (h : obstruction P K J = true) : BddAbove (valid P K) :=
  ((window_bounded hp hk hj).mpr h).mono (valid_subset hp hk hj)

theorem final_criterion (hp : 1 ≤ P) (hk : 1 ≤ K) :
    Ray.FinalTest P K ↔ (∀ᶠ z : ℝ in atTop, z ∈ valid P K) ∨
      ∃ J ≥ firstOddAtLeast K, obstruction P K J = true := by
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨c,hc⟩
    let J := max (firstOddAtLeast K) c.k
    have hj : firstOddAtLeast K ≤ J := le_max_left _ _
    exact ⟨J,hj,(decides hp hk hj).mpr ⟨c,le_max_right _ _,hc⟩⟩
  rintro ⟨J,hj,h⟩
  obtain ⟨c,_,hc⟩ := (decides hp hk hj).mp h
  exact ⟨c,hc⟩

end Patterns.Weighted.Space
