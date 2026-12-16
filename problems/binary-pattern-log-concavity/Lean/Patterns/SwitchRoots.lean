import Patterns.SwitchDecay

/-! The only four switch weights, with disjoint rational brackets. -/

noncomputable section
namespace Patterns.Weighted.Switch

/-- An equality between the two cutoff candidates. -/
def Root (k : ℕ) (t : ℝ) : Prop := 0 < t ∧ compareAt k t = 1

/-- Rational enclosures for the effective weight, independent of the length
and split of the extra factor. -/
def bracket (k : ℕ) (t : ℝ) : Prop :=
  (k=2 ∧ 1594320919/10^10 < t ∧ t < 1594320920/10^10) ∨
  (k=4 ∧ 3948754562/10^10 < t ∧ t < 3948754563/10^10) ∨
  (k=6 ∧ 6681003682/10^10 < t ∧ t < 6681003683/10^10) ∨
  (k=8 ∧ 9760157101/10^10 < t ∧ t < 9760157102/10^10)

theorem Root.unique {k : ℕ} (hk : 1 ≤ k) {s t : ℝ} (hs : Root k s)
    (ht : Root k t) : s=t := by
  rcases lt_trichotomy s t with h|h|h
  · exact ((compare_strict k hk hs.1.le h).ne (hs.2.trans ht.2.symm)).elim
  · exact h
  · exact ((compare_strict k hk ht.1.le h).ne (ht.2.trans hs.2.symm)).elim

theorem Root.sign {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : Root k t)
    {x : ℝ} (hx : 0 ≤ x) :
    (compareAt k x < 1 ↔ x < t) ∧ (compareAt k x = 1 ↔ x=t) ∧
    (1 < compareAt k x ↔ t < x) := by
  rw [← ht.2]
  rcases lt_trichotomy x t with h|h|h
  · have h' := compare_strict k hk hx h
    simp [h,h.ne,h.not_gt,h',h'.ne,h'.not_gt]
  · subst x; simp
  · have h' := compare_strict k hk ht.1.le h
    simp [h,h.ne',h.not_gt,h',h'.ne',h'.not_gt]

private theorem locate (k : ℕ) (a b : ℝ)
    (ha : 0 < a) (hb : b ≤ 1) (hab : a ≤ b) (hl : compareAt k a < 1)
    (hr : 1 < compareAt k b) :
    ∃ t, Root k t ∧ a < t ∧ t < b := by
  have hc := (compare_continuous k).mono (Set.Icc_subset_Icc ha.le hb)
  obtain ⟨t,⟨ht,ht'⟩,h⟩ := intermediate_value_Icc hab hc (show (1:ℝ) ∈
    Set.Icc (compareAt k a) (compareAt k b) from ⟨hl.le,hr.le⟩)
  exact ⟨t,⟨ha.trans_le ht,h⟩,ht.lt_of_ne (by rintro rfl; exact hl.ne h),
    ht'.lt_of_ne (by rintro rfl; exact hr.ne' h)⟩

set_option maxHeartbeats 1200000 in
theorem four_roots (k : ℕ) (hk : 1 ≤ k) (he : k%2=0) (hu : k < 10) :
    ∃ t, Root k t ∧ bracket k t := by
  have : k=2 ∨ k=4 ∨ k=6 ∨ k=8 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> norm_num only [bracket,
    true_and,false_and,false_or,or_false] <;>
    apply locate <;> norm_num [compareAt,loss,pol]

theorem root_location {k : ℕ} (hk : 1 ≤ k) (he : k%2=0)
    {t : ℝ} (ht : Root k t) (hu : t ≤ 1) : bracket k t := by
  by_cases h : k < 10
  · obtain ⟨s,hs,hb⟩ := four_roots k hk he h
    rwa [ht.unique hk hs]
  · exact ((compare_tail k (by omega) he ht.1.le hu).ne ht.2).elim

end Patterns.Weighted.Switch
