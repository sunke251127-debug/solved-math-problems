import Patterns.SecondSmall

/-!
# The first three pairs in the sign table

For P = 2 the additional fourteen rows continue the complete
check through 59. The two larger scores for P = 3 are individual
checks. No monotonicity in the score is assumed.
-/

namespace Patterns.Weighted.Second.Bounds

private def twoData : List ℕ :=
  [21530449498303471, 23387556008514502, 25306292968053486, 27285696600659087,
   29324881380947698, 31423028648781325, 33579377577246931, 35793217881585825,
   38063883843494879, 40390749348111356, 42773223713779523, 45210748151757364,
   47702792733176092, 50248853769362870]

def twoLower (j : ℕ) := twoData[(j-33)/2]?.getD 0

private def twoTest (j : ℕ) : Bool :=
  decide (Check 2 j (twoLower j) (10^14) (decide (j ≤ 57)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
private theorem two_passes :
    (List.range 14).all (fun i => twoTest (2*i+33)) = true := by
  decide +kernel

theorem two_check {j : ℕ} (hl : 33 ≤ j) (ho : j%2=1) (hu : j ≤ 59) :
    Check 2 j (twoLower j) (10^14) (decide (j ≤ 57)) := by
  have h := List.all_eq_true.mp two_passes ((j-33)/2) (List.mem_range.mpr (by omega))
  rw [show 2*((j-33)/2)+33=j by omega] at h
  exact of_decide_eq_true h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
theorem three_checks :
    Check 3 689 6847814121743601340 (10^14) true ∧
    Check 3 691 6881796617250628752 (10^14) false := by
  decide +kernel

variable {Z : ℝ} (w : Family Z) {j : ℕ}

theorem two_sign (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hj : 2 < j) (ho : j%2 = 1) (hu : j ≤ 59)
    (ht : 0 < w.z) (he : Axis.firstCoeff 2 j w.z = 0) :
    (0 < correction w j ↔ j ≤ 57) ∧ (correction w j < 0 ↔ j = 59) := by
  rcases le_or_gt j 31 with hl|hl
  · have h := (small_sign w hb hs hp hj ho hl ht he).1.mpr (.inl (by decide))
    exact ⟨iff_of_true h (by omega),iff_of_false h.not_gt (by omega)⟩
  have h := certify (two_check (by omega) ho hu) w hb hs hp ht he
  simp only [decide_eq_true_eq] at h
  split at h
  · exact ⟨iff_of_true h (by omega),iff_of_false h.not_gt (by omega)⟩
  · exact ⟨iff_of_false h.not_gt (by omega),iff_of_true h (by omega)⟩

theorem three_sign (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 3)
    (ht : 0 < w.z) :
    (Axis.firstCoeff 3 689 w.z = 0 → 0 < correction w 689) ∧
    (Axis.firstCoeff 3 691 w.z = 0 → correction w 691 < 0) :=
  ⟨fun h => certify three_checks.1 w hb hs hp ht h,
    fun h => certify three_checks.2 w hb hs hp ht h⟩

end Patterns.Weighted.Second.Bounds
