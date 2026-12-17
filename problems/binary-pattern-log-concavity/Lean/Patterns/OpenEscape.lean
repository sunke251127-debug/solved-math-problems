import Patterns.OpenInfimum

/-! When the baseline wins strictly and the lower weight is positive,
no bounded set of extra lengths suffices. -/

noncomputable section
open Filter Topology
namespace Patterns.Weighted.Switch.Band

variable (q : Band)

theorem later (K : ℕ) (hK : 1 ≤ K) (he : K%2=0) (w : Family) (hw : q.member w)
    (k : ℕ) (hk : K < k) : upperCol K q.endpoint ≤ w.baseLimit k := by
  have h := w.descending_odd hw.1 hw.2.1 (K+1) (by omega) (by omega)
  have hh : w.best false (K+1) = w.baseLimit (K+1) := min_eq_left h.le
  have hl := (w.best_isLeast false (K+1) (by omega)).2
    (show w.baseLimit k ∈ _ from ⟨k,hk,rfl⟩)
  rw [hh,(q.consecutive w hw K hK he).2] at hl
  exact (upper_anti K w.effective_range.1 (q.effective_bound w hw)).trans hl

theorem capped (K : ℕ) (hK : 1 ≤ K) (he : K%2=0) (w : Family) (hw : q.member w)
    (B : ℕ) (hB : w.a+w.b < B) :
    lowerCol K (q.l/(B:ℝ)^2) ≤ w.baseLimit K := by
  have hp : w.model.p ≤ (B:ℝ) := by
    change (w.a:ℝ)+w.b ≤ (B:ℝ)
    exact_mod_cast hB.le
  have h0 := zero_lt_one.trans_le w.model.hp
  have ha := div_nonneg q.hl (sq_nonneg (B:ℝ))
  have hb : q.l/(B:ℝ)^2 ≤ w.effective :=
    (div_le_div_of_nonneg_left q.hl (sq_pos_of_pos h0)
      (pow_le_pow_left₀ h0.le hp _)).trans
      (div_le_div_of_nonneg_right hw.2.2.2.1 (sq_nonneg _))
  rw [(q.consecutive w hw K hK he).1]
  rcases hb.eq_or_lt with h|h
  · rw [h]
  · exact (lower_mono K hK ha h).le

theorem escape (K : ℕ) (hK : 1 ≤ K) (he : K%2=0)
    (hl : 0 < q.l) (ht : oddTerm K q.endpoint < 1)
    (v : ℕ → Family) (n k : ℕ → ℕ)
    (hv : ∀ i, q.member (v i)) (hn : ∀ i, 1 ≤ n i) (hk : ∀ i, K ≤ k i)
    (hi : ∀ i, 0 < (v i).words (n i) (k i))
    (hr : ∀ i, Window.Box.region (v i) (n i) (k i))
    (h : Tendsto (fun i => (v i).gap false (n i) (k i)) atTop (𝓝 (q.best K))) :
    (∀ᶠ i in atTop, k i=K) ∧ Tendsto (fun i => (v i).a+(v i).b) atTop atTop := by
  have hu := (test_iff K _).1.mpr ht
  rw [best,min_eq_left hu.le] at h
  have hw (i : ℕ) := word_strict (v i) (n i) (k i) (hn i) (hK.trans (hk i)) (hi i) (hr i)
  have heq : ∀ᶠ i in atTop, k i=K := by
    filter_upwards [h.eventually_lt_const hu] with i h'
    by_contra hh
    exact h'.not_ge ((q.later K hK he _ (hv i) _ (lt_of_le_of_ne (hk i) (Ne.symm hh))).trans
      (hw i).le)
  refine ⟨heq,tendsto_atTop.2 ?_⟩
  intro B
  by_cases hB : B=0
  · simp [hB]
  have hs : baseline K < lowerCol K (q.l/(B:ℝ)^2) := by
    rw [← base_lower K hK]
    exact lower_mono _ hK le_rfl (by positivity)
  filter_upwards [heq,h.eventually_lt_const hs] with i h' hi'
  by_contra! hlow
  have he' := q.capped K hK he _ (hv i) B hlow
  have hi'' := hw i
  rw [h'] at hi'' hi'
  exact hi'.not_ge (he'.trans hi''.le)

end Patterns.Weighted.Switch.Band
