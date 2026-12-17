import Patterns.SwitchLaw

/-! Uniform exclusion of late changes of the minimizing column. -/

noncomputable section
namespace Patterns.Weighted.Switch

private theorem loss_decay (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    4*loss (k+2) x ≤ loss k x := by
  have h₁ : pol x k ≤ pol x (k+1) := by
    cases k with
    | zero => simp [pol]
    | succ i =>
      rw [pol]
      exact le_add_of_nonneg_right (mul_nonneg hx (pol_pos hx i).le)
  have h₂ : 2*x*pol x k ≤ pol x (k+2) := by
    rw [pol]
    linarith only [h₁, mul_le_of_le_one_left (pol_pos hx k).le hu]
  have h₃ := pow_le_pow_left₀ (mul_nonneg (by positivity) (pol_pos hx k).le) h₂ 2
  rw [loss,loss,← mul_div_assoc,
    div_le_div_iff₀ (sq_pos_of_pos (pol_pos hx _)) (sq_pos_of_pos (pol_pos hx _)),
    pow_add]
  nlinarith only [mul_le_mul_of_nonneg_left h₃ (pow_nonneg hx k)]

theorem compare_decay (k : ℕ) (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    compareAt (k+2) x ≤ compareAt k x := by
  have hr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ha : ((k:ℝ)+2+3)*(k+2+1)^2 ≤ 4*((k+3)*(k+1)^2) := by
    have h : 0 ≤ 3*(k:ℝ)^2-11 := by nlinarith
    nlinarith only [mul_nonneg (show 0 ≤ (k:ℝ)+3 by positivity) h]
  have hb : ((k:ℝ)+2+2)^3 ≤ 4*(k+2)^3 := by
    nlinarith only [show (4:ℝ) ≤ (k:ℝ)^2 by nlinarith,pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) 3]
  have hn (j : ℕ) : 0 ≤ loss j x := div_nonneg (pow_nonneg hx _) (sq_nonneg _)
  unfold compareAt
  push_cast
  rw [show k+2+1=k+1+2 by omega]
  apply add_le_add
  · have h := mul_le_mul_of_nonneg_right ha (hn (k+2))
    nlinarith only [h,mul_le_mul_of_nonneg_left (loss_decay k hx hu)
      (show 0 ≤ ((k:ℝ)+3)*(k+1)^2 by positivity)]
  · have h := mul_le_mul_of_nonneg_right hb (hn (k+1+2))
    nlinarith only [h,mul_le_mul_of_nonneg_left (loss_decay (k+1) hx hu)
      (show 0 ≤ ((k:ℝ)+2)^3 by positivity)]

theorem compare_tail (k : ℕ) (hk : 10 ≤ k) (he : k%2=0)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    compareAt k x < 1 := by
  obtain ⟨j,rfl⟩ : ∃ j, k=10+2*j := ⟨(k-10)/2,by omega⟩
  clear hk he
  induction j with
  | zero =>
    have h : compareAt 10 1 < 1 := by norm_num [compareAt,loss,pol]
    rcases hu.eq_or_lt with rfl|hl
    · exact h
    · exact (compare_strict 10 (by decide) hx hl).trans h
  | succ j ih =>
    rw [show 10+2*(j+1)=10+2*j+2 by omega]
    exact (compare_decay _ (by omega) hx hu).trans_lt ih

end Patterns.Weighted.Switch
