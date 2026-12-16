import Patterns.SwitchColumn

/-! Comparing the odd column to the infimum of the even column when
the length can be arbitrarily large. The odd-column term alone survives. -/

noncomputable section
namespace Patterns.Weighted.Switch

def oddTerm (k : ℕ) (x : ℝ) := ((k:ℝ)+2)^3 * loss (k+1) x

theorem oddTerm_strict (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    oddTerm k x < oddTerm k y :=
  mul_lt_mul_of_pos_left (loss_strict (k+1) (by omega) hx h) (by positivity)

theorem oddTerm_continuous (k : ℕ) :
    ContinuousOn (oddTerm k) (Set.Icc (0:ℝ) 1) := by
  have h (j : ℕ) : Continuous (fun x => pol x j) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      match j with
      | 0 | 1 => simp [pol,continuous_const]
      | i+2 =>
        simp only [pol]
        exact (ih (i+1) (by omega)).add (continuous_id.mul (ih i (by omega)))
  exact continuousOn_const.mul ((continuousOn_id.pow _).div
    ((h _).continuousOn.pow _) (fun x hx => (sq_pos_of_pos (pol_pos hx.1 _)).ne'))

theorem oddTerm_tail (k : ℕ) (hk : 8 ≤ k) (he : k%2=0) {x : ℝ} (hx : 0 ≤ x)
    (hu : x ≤ 1) : oddTerm k x < 1 := by
  by_cases hh : k=8
  · subst k
    have hc : oddTerm 8 1 < 1 := by norm_num [oddTerm,loss,pol]
    rcases hu.eq_or_lt with h|h
    · rwa [h]
    · exact (oddTerm_strict 8 hx h).trans hc
  have h : 0 ≤ ((k:ℝ)+3)*(k+1)^2*loss k x := by unfold loss; positivity
  exact (le_add_of_nonneg_left h).trans_lt (compare_tail k (by omega) he hx hu)

def OpenRoot (k : ℕ) (t : ℝ) := 0 < t ∧ oddTerm k t = 1

def openBracket (k : ℕ) (t : ℝ) : Prop :=
  (k=2 ∧ 3584592542/10^10 < t ∧ t < 3584592543/10^10) ∨
  (k=4 ∧ 6375200844/10^10 < t ∧ t < 6375200845/10^10) ∨
  (k=6 ∧ 9571504706/10^10 < t ∧ t < 9571504707/10^10)

theorem OpenRoot.unique {k : ℕ} {s t : ℝ} (hs : OpenRoot k s)
    (ht : OpenRoot k t) : s=t := by
  rcases lt_trichotomy s t with h|h|h
  · exact ((oddTerm_strict k hs.1.le h).ne (hs.2.trans ht.2.symm)).elim
  · exact h
  · exact ((oddTerm_strict k ht.1.le h).ne (ht.2.trans hs.2.symm)).elim

theorem OpenRoot.sign {k : ℕ} {t : ℝ} (ht : OpenRoot k t)
    {x : ℝ} (hx : 0 ≤ x) :
    (oddTerm k x < 1 ↔ x < t) ∧ (oddTerm k x = 1 ↔ x=t) ∧
    (1 < oddTerm k x ↔ t < x) := by
  rw [← ht.2]
  rcases lt_trichotomy x t with h|h|h
  · have h' := oddTerm_strict k hx h
    simp [h,h.ne,h.not_gt,h',h'.ne,h'.not_gt]
  · subst x; simp
  · have h' := oddTerm_strict k ht.1.le h
    simp [h,h.ne',h.not_gt,h',h'.ne',h'.not_gt]

private theorem open_locate (k : ℕ) (a b : ℝ)
    (ha : 0 < a) (hb : b ≤ 1) (hab : a ≤ b) (hl : oddTerm k a < 1)
    (hr : 1 < oddTerm k b) :
    ∃ t, OpenRoot k t ∧ a < t ∧ t < b := by
  have hc := (oddTerm_continuous k).mono (Set.Icc_subset_Icc ha.le hb)
  obtain ⟨t,⟨ht,ht'⟩,h⟩ := intermediate_value_Icc hab hc (show (1:ℝ) ∈
    Set.Icc (oddTerm k a) (oddTerm k b) from ⟨hl.le,hr.le⟩)
  exact ⟨t,⟨ha.trans_le ht,h⟩,ht.lt_of_ne (by rintro rfl; exact hl.ne h),
    ht'.lt_of_ne (by rintro rfl; exact hr.ne' h)⟩

set_option maxHeartbeats 1200000 in
theorem three_open_roots (k : ℕ) (hk : 1 ≤ k) (he : k%2=0) (hu : k < 8) :
    ∃ t, OpenRoot k t ∧ openBracket k t := by
  have : k=2 ∨ k=4 ∨ k=6 := by omega
  rcases this with rfl|rfl|rfl <;> norm_num only [openBracket,
    true_and,false_and,false_or,or_false] <;>
    apply open_locate <;> norm_num [oddTerm,loss,pol]

theorem open_location {k : ℕ} (hk : 1 ≤ k) (he : k%2=0)
    {t : ℝ} (ht : OpenRoot k t) (hu : t ≤ 1) : openBracket k t := by
  by_cases h : k < 8
  · obtain ⟨s,hs,hb⟩ := three_open_roots k hk he h
    rwa [ht.unique hs]
  · exact ((oddTerm_tail k (by omega) he ht.1.le hu).ne ht.2).elim


theorem oddTerm_small (k : ℕ) (hk : 1 ≤ k) (he : k%2=0)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/4) : oddTerm k x < 1 := by
  by_cases h : k < 8
  · obtain ⟨t,ht,hb⟩ := three_open_roots k hk he h
    apply (ht.sign hx).1.mpr
    rcases hb with ⟨_,ha,_⟩|⟨_,ha,_⟩|⟨_,ha,_⟩ <;> linarith
  · exact oddTerm_tail k (by omega) he hx (by linarith)

end Patterns.Weighted.Switch
