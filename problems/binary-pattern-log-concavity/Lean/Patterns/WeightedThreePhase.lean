import Patterns.WeightedThreeAll

/-! The four uncut constants and the only possible obstruction to
ordinary log-concavity for length-three extra factors. -/

noncomputable section
namespace Patterns.Weighted.Family

variable (w : Family)

/-- The four sharp constants on the original scale. -/
def threeConstant : ℝ :=
  if w.base then
    if w.start then 2/3*(1-2*w.z) else 1-w.z*(2-w.z)/(2+w.z)^2
  else
    if w.start then 1-2*w.z*(2-w.z)/(2+w.z)^2 else 1-w.z

theorem weighted_three_best (hp : w.a+w.b=1) :
    w.best false 1 = w.threeConstant := by
  have hp' : (w.a:ℝ)+w.b=1 := by exact_mod_cast hp
  have hz := w.hz
  have hz' := w.hz'
  have ht : 0 ≤ 2-w.z := by linarith
  have h₁ : 0 ≤ 2*w.z^2/(1+w.z)^2 := by positivity
  have h₂ : 0 ≤ w.z*(2-w.z)/(2+w.z)^2 := by positivity
  have h₃ : 0 ≤ 2*w.z^2*(2-w.z)/(2+w.z+2*w.z)^2 := by positivity
  cases hb : w.base <;> cases hs : w.start <;>
    norm_num [best, threeConstant, cutoff, column, scale, gamma, mass, det,
      correction, model, hp', hb, hs]
  all_goals
    first | (rw [min_eq_left]; · ring1) | (rw [min_eq_right]; · ring1)
    ring_nf at h₁ h₂ h₃ ⊢
    linarith only [h₁,h₂,h₃,hz,ht]

theorem weighted_three_positive_tail (hp : w.a+w.b=1)
    (hb : w.base=true) (hs : w.start=true) : 0 < w.best false 2 := by
  have hp' : (w.a:ℝ)+w.b=1 := by exact_mod_cast hp
  have hz := w.hz
  have hz' := w.hz'
  norm_num [best, cutoff, column, scale, gamma, mass, det, correction, model,
    hp', hb, hs, lt_min_iff]
  constructor
  · positivity
  · have hh : 4*w.z^3 < (1+w.z+w.z)^2 := by
      nlinarith only [hz,mul_nonneg (sq_nonneg w.z) (sub_nonneg.mpr hz')]
    have hr := (div_lt_one (by positivity : 0 < (1+w.z+w.z)^2)).mpr hh
    ring_nf at hr ⊢
    linarith only [hr]


theorem weighted_three_zero_iff (hp : w.a+w.b=1) :
    0 ≤ w.best false 1 ↔ (w.base=true → w.start=true → w.z ≤ 1/2) := by
  have hz := w.hz
  have hz' := w.hz'
  have h₁ : w.z*(2-w.z)/(2+w.z)^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h₂ : 2*w.z*(2-w.z)/(2+w.z)^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  rw [w.weighted_three_best hp]
  cases hb : w.base <;> cases hs : w.start <;>
    simp [threeConstant,hb,hs] <;> try linarith
  constructor <;> intro h <;> linarith

private theorem lc_iff (n k : ℕ) (hu : 0 < w.words n k) :
    0 < w.gap false n k ↔ w.words n (k-1)*w.words n (k+1) < w.words n k^2 := by
  simp only [gap,Bool.false_eq_true,if_false,
    mul_pos_iff_of_pos_left (by positivity : (0:ℝ) < k+1),
    sub_pos, div_lt_one (sq_pos_of_pos hu)]

/-- At positive entries, the sharp condition for all lengths. -/
theorem weighted_three_all_lengths_iff (hp : w.a+w.b=1) :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → 0 < w.words n k →
      w.words n (k-1)*w.words n (k+1) < w.words n k^2) ↔
    (w.base=true → w.start=true → w.z ≤ 1/2) := by
  rw [← w.weighted_three_zero_iff hp, ← w.weighted_three_uniform_iff hp false 1 le_rfl]
  exact forall_congr' fun n => forall_congr' fun k =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hu =>
      (w.lc_iff n k hu).symm

/-- No violation of ordinary log-concavity can occur beyond column one. -/
theorem weighted_three_tail (hp : w.a+w.b=1) (n k : ℕ) (hn : 1 ≤ n)
    (hk : 2 ≤ k) (hu : 0 < w.words n k) :
    w.words n (k-1)*w.words n (k+1) < w.words n k^2 := by
  by_cases h : w.base=true ∧ w.start=true
  · exact (w.lc_iff n k hu).mp ((w.weighted_three_positive_tail hp h.1 h.2).trans
      (w.weighted_three_cutoff_bound hp false 2 (by decide) n k hn hk hu))
  · exact (w.weighted_three_all_lengths_iff hp).mpr
      (fun hb hs => (h ⟨hb,hs⟩).elim) _ _ hn (by omega) hu

end Patterns.Weighted.Family
