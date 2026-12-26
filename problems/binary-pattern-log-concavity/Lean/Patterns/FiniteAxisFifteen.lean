import Patterns.FiniteAxisFirst

/-!
# A whole-axis certificate for the first fifteen word lengths

The computed part asks for a sufficient sign condition on *both*
branches, for each possible center and cutoff. The proof below
translates that condition into persistence for the same finite center.
-/

namespace Patterns.Weighted.FiniteAxis
open Axis Joint IntPoly

variable {P K M N : ℕ} {c : Center} {x y U : ℝ}

set_option maxHeartbeats 600000 in
theorem through_fifteen {n : ℕ} (hn : 1 ≤ n) (ht : n ≤ 15) :
    verify retained n = true := by
  by_cases h : n ≤ 8
  · exact allPos_sound through_eight hn h
  interval_cases n <;> decide +kernel

theorem irreversible (hp : 1 ≤ P) (hk : 1 ≤ K) (hn : c.n ≤ 15)
    (hx : 0 ≤ x) (hy : x ≤ y) (hf : fails P K c x) : fails P K c y := by
  have hi : 0 < x := hx.lt_of_ne (by
    rintro rfl
    exact hf.2.2.not_ge (unit_strict hp hk ⟨le_rfl,zero_le_one⟩ c hf.1 hf.2.1).le)
  exact single_sound hp (verify_sound hp hk hx hf (through_fifteen c.hn hn)).2 hi hy hf

theorem permanent (hp : 1 ≤ P) (hk : 1 ≤ K) (hm : M ≤ 15)
    (hx : 0 ≤ x) (hy : x ≤ y) (hf : boundedFailure P K M x) :
    boundedFailure P K M y := by
  obtain ⟨c,hn,hc⟩ := hf
  exact ⟨c,hn,irreversible hp hk (hn.trans hm) hx hy hc⟩

theorem no_marks (hp : 1 ≤ P) (hk : 1 ≤ K) (hm : M ≤ 15) (hn : M ≤ N) (U : ℝ) :
    marks P K M N U = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro t ⟨_,he,x,hx,hxt,hf,_⟩
  exact he (extend_failure hn (permanent hp hk hm hx hxt.le hf))

theorem cleared_fifteen (hm : M ≤ 15) (hn : M ≤ N) :
    Cleared M N := by
  refine (certificate hn).mpr ?_
  intro p hp
  rw [no_marks hp.1.1 hp.2.1 hm hn,Set.ncard_empty]
  exact Nat.zero_le _

theorem witness_length (hp : 1 ≤ P) (hk : 1 ≤ K) (hn : M ≤ N)
    (h : Mixed P K M N U) : 16 ≤ M := by
  by_contra! hm
  apply (marks_iff hp hk hn).mp _ h
  rw [no_marks hp hk (by omega) hn,Set.ncard_empty]
  exact Nat.zero_le _

/-- An observation that fails before a valid weight must be longer
than the entire range covered by the sign certificate. -/
theorem before_valid (hp : 1 ≤ P) (hk : 1 ≤ K) (hx : 0 ≤ x) (hy : x ≤ y)
    (hf : fails P K c x) (hv : y ∈ valid P K) : 16 ≤ c.n := by
  by_contra! hl
  exact LocalAxis.invalid hp hk (irreversible hp hk (by omega) hx hy hf) hv

end Patterns.Weighted.FiniteAxis
