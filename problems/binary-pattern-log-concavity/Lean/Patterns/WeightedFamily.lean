import Patterns.WeightedBridge

/-! Weighted lower-bound obstructions directly from counts of binary words. -/

noncomputable section
open Filter Topology

namespace Patterns.Weighted.Family

variable {Z : ℝ} (w : Family Z)

theorem words_leading (k : ℕ) :
    Tendsto (fun n => w.words n k / (n : ℝ)^(k+w.model.degreeShift)) atTop
      (𝓝 (mass w.model (k+w.model.rowShift) / ((k+w.model.degreeShift).factorial : ℝ))) := by
  have hp : w.model.p = ((w.a+w.b : ℕ) : ℝ) := by simp [model]
  apply (entry_leading w.model (w.a+w.b) hp w.offset k).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [words_eq_entry w _ _ hn]

/-- Setting useDegree to false gives the original scale k+1. Setting it
to true uses the degree of the counting polynomial plus one. -/
def gap (useDegree : Bool) (n k : ℕ) : ℝ :=
  ((if useDegree then (k : ℝ)+w.model.degreeShift else k) + 1) *
    (1 - w.words n (k-1) * w.words n (k+1) / w.words n k^2)

def correction (useDegree : Bool) : ℝ :=
  if useDegree then 0 else w.model.degreeShift

private theorem gap_eq (useDegree : Bool) (n k : ℕ) (hn : 1 ≤ n) :
    w.gap useDegree n k =
      Weighted.gap w.model (w.a+w.b) w.offset (w.correction useDegree) n k := by
  unfold gap Weighted.gap
  rw [words_eq_entry w _ _ hn, words_eq_entry w _ _ hn, words_eq_entry w _ _ hn]
  unfold scale correction
  cases useDegree
  · simp only [Bool.false_eq_true, if_false, Nat.cast_add]
    rw [← mul_assoc, show (k : ℝ) + w.model.degreeShift + 1 =
      (k : ℝ) + 1 + w.model.degreeShift by ring, div_mul_cancel₀ _ (by positivity)]
  · simp [div_self (show (k : ℝ)+1 ≠ 0 by positivity)]

theorem gap_tendsto (useDegree : Bool) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => w.gap useDegree n k) atTop
      (𝓝 (column w.model (w.correction useDegree) k)) := by
  have hp : w.model.p = ((w.a+w.b : ℕ) : ℝ) := by simp [model]
  apply (Weighted.gap_tendsto w.model (w.a+w.b) hp w.offset _ k hk).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (gap_eq w useDegree n k hn).symm

/-- Smaller of the first two limits. For the default bound this is the least
fixed-column limit on the retained tail. -/
def best (useDegree : Bool) (K : ℕ) : ℝ :=
  cutoff w.model (w.correction useDegree) K

theorem best_isLeast (w : Family) (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    IsLeast {v : ℝ | ∃ k : ℕ, K ≤ k ∧ column w.model (w.correction useDegree) k = v}
      (w.best useDegree K) := by
  apply cutoff_isLeast w.model _ _ K hK
  · unfold correction
    split <;> positivity
  · cases useDegree <;> simp [correction, model]
    split <;> norm_num

/-- Some column among K and K+1 approaches the proposed optimal bound. -/
theorem best_tendsto (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    ∃ k, (k = K ∨ k = K+1) ∧
      Tendsto (fun n => w.gap useDegree n k) atTop (𝓝 (w.best useDegree K)) := by
  have hp : w.model.p = ((w.a+w.b : ℕ) : ℝ) := by simp [model]
  obtain ⟨k, hk, h⟩ := cutoff_tendsto w.model (w.a+w.b) hp w.offset
    (w.correction useDegree) K hK
  refine ⟨k, hk, h.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (gap_eq w useDegree n k hn).symm

/-- No number larger than the cutoff formula can bound the word statistic,
even if all word lengths below any given N are discarded. -/
theorem larger_fails (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) (x : ℝ)
    (hx : w.best useDegree K < x) (N : ℕ) :
    ∃ n k, 1 ≤ n ∧ N ≤ n ∧ (k = K ∨ k = K+1) ∧ 0 < words w n k ∧
      w.gap useDegree n k < x := by
  obtain ⟨k, hk, h⟩ := best_tendsto w useDegree K hK
  have hv : 0 < mass w.model (k+w.model.rowShift) /
      ((k+w.model.degreeShift).factorial : ℝ) := by
    apply div_pos (mass_pos _ _)
    exact_mod_cast Nat.factorial_pos _
  have he := (words_leading w k).eventually_const_lt hv
  obtain ⟨n, hn, hn', hgap⟩ :=
    ((eventually_ge_atTop (max N 1)).and (he.and (h.eventually_lt_const hx))).exists
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact ⟨n, k, by omega, by omega, hk,
    (div_pos_iff_of_pos_right (pow_pos hpos _)).mp hn', hgap⟩

end Patterns.Weighted.Family
