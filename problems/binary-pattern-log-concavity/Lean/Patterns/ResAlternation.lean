import Patterns.WeightedFamily

/-! Fixed-column obstruction for every positive activity, without a cap at one. -/

noncomputable section
namespace Patterns.Weighted.Family
open Filter Topology

variable {Z : ℝ} (w : Family Z)

/-- Positive weight for which the boundary cancels the second characteristic root. -/
def balanced : Prop := w.base ≠ w.start ∧ w.z = (w.a : ℝ) + w.b + 1

theorem seed_zero_iff (hz : 0 < w.z) :
    w.model.boundary * (w.model.p + w.model.boundary) - w.model.z = 0 ↔ w.balanced := by
  by_cases h : w.base = w.start
  · simp [balanced, model, h, hz.ne']
  · simp [balanced, model, h, sub_eq_zero]
    exact eq_comm

theorem supported_eventually (k : ℕ) :
    ∀ᶠ n in atTop, 0 < w.words n k := by
  have hv : 0 < mass w.model (k+w.model.rowShift) /
      ((k+w.model.degreeShift).factorial : ℝ) :=
    div_pos (mass_pos _ _) (by exact_mod_cast Nat.factorial_pos _)
  filter_upwards [(w.words_leading k).eventually_const_lt hv, eventually_ge_atTop 1]
    with n hn h
  have hp : (0:ℝ) < n := by exact_mod_cast h
  exact (div_pos_iff_of_pos_right (pow_pos hp _)).mp hn

theorem degree_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => w.gap true n k) atTop (𝓝 (gamma w.model k)) := by
  have h := w.gap_tendsto true k hk
  simpa [column, correction, scale, div_self (show (k:ℝ)+1 ≠ 0 by positivity)] using h

/-- Unbalanced activities force opposite strict signs between every pair of
successive positive columns, all along the length tail for that pair. -/
theorem adjacent_straddle (hz : 0 < w.z) (hn : ¬ w.balanced) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n in atTop, 0 < w.words n k ∧ 0 < w.words n (k+1) ∧
      (w.gap true n k - 1) * (w.gap true n (k+1) - 1) < 0 := by
  have hd : det w.model k ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (neg_ne_zero.mpr hz.ne')) (mt (w.seed_zero_iff hz).mp hn)
  have hstep : det w.model (k+1) = -w.z * det w.model k := by
    unfold det
    rw [show k+1+w.model.rowShift-1=k+w.model.rowShift-1+1 by omega, pow_succ]
    change _ * -w.z * _ = _
    ring
  have hsign : det w.model k * det w.model (k+1) < 0 := by
    rw [hstep]
    nlinarith only [mul_pos hz (sq_pos_of_ne_zero hd)]
  have hlim : (gamma w.model k-1)*(gamma w.model (k+1)-1) < 0 := by
    have h1 : (0:ℝ) < k := by exact_mod_cast hk
    have h2 := mass_pos w.model (k+w.model.rowShift)
    have h3 := mass_pos w.model (k+1+w.model.rowShift)
    simp only [gamma, add_sub_cancel_left]
    rw [div_mul_div_comm, mul_mul_mul_comm]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hsign) (by positivity)
  exact (w.supported_eventually k).and ((w.supported_eventually (k+1)).and
    ((((w.degree_tendsto k hk).sub_const 1).mul
      ((w.degree_tendsto (k+1) (by omega)).sub_const 1)).eventually_lt_const hlim))

/-- One of the two specified columns fails for every sufficiently long word length. -/
theorem adjacent_failure (hz : 0 < w.z) (hn : ¬ w.balanced) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n in atTop, ∃ j, (j = k ∨ j = k+1) ∧ 0 < w.words n j ∧ w.gap true n j < 1 := by
  filter_upwards [w.adjacent_straddle hz hn k hk] with n h
  rcases lt_or_ge (w.gap true n k) 1 with ha|ha
  · exact ⟨k, Or.inl rfl, h.1, ha⟩
  refine ⟨k+1, Or.inr rfl, h.2.1, ?_⟩
  by_contra! hb
  exact h.2.2.not_ge (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))

theorem balanced_limit (hb : w.balanced) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => w.gap true n k) atTop (𝓝 1) := by
  have hd : det w.model k = 0 := by
    simp only [det, model, if_neg hb.1, hb.2]
    ring
  simpa [gamma, hd] using w.degree_tendsto k hk

end Patterns.Weighted.Family
