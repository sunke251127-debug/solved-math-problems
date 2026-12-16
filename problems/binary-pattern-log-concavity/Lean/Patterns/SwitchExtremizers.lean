import Patterns.SwitchMin
import Patterns.WeightedThreeAll

/-! An extremizing sequence may move between tied columns.
No length can recur infinitely often. -/

noncomputable section
namespace Patterns.Weighted.Family
open Filter Topology

variable (w : Family)

theorem weighted_three_extremizers (hp : w.a+w.b=1)
    (u : Bool) (hw : 0 < w.z ∨ 0 < w.correction u) (K : ℕ) (hK : 1 ≤ K)
    (len col : ℕ → ℕ)
    (hs : ∀ i, 1 ≤ len i ∧ K ≤ col i ∧ 0 < w.words (len i) (col i)) :
    Tendsto (fun i => w.gap u (len i) (col i)) atTop (𝓝 (w.best u K)) ↔
      (∀ᶠ i in atTop, w.minimizing u K (col i)) ∧ Tendsto len atTop atTop := by
  constructor
  · intro hg
    have hpair : ∀ᶠ i in atTop, col i=K ∨ col i=K+1 := by
      filter_upwards [hg.eventually_lt_const (w.best_strict_two u hw K hK)] with i hi
      obtain ⟨hn,hk,hu⟩ := hs i
      by_contra! he
      exact hi.asymm (w.weighted_three_cutoff_bound hp u (K+2) (by omega) (len i) (col i)
        hn (by omega) hu)
    have hchoose (j : ℕ) (hj : K ≤ j) : ∀ᶠ i in atTop, col i=j →
        column w.model (w.correction u) j = w.best u K := by
      rcases ((w.best_isLeast u K hK).2 ⟨j,hj,rfl⟩).eq_or_lt with he|hl
      · exact Eventually.of_forall fun _ _ => he.symm
      filter_upwards [hg.eventually_lt_const hl] with i hi
      intro he
      obtain ⟨hn,hk,hu⟩ := hs i
      rw [he] at hi hu
      exact (hi.asymm (w.weighted_three_column_bound hp u (len i) j hn (by omega) hu)).elim
    have hmin : ∀ᶠ i in atTop, w.minimizing u K (col i) := by
      filter_upwards [hpair,hchoose K le_rfl,hchoose (K+1) (by omega)] with i hi hl hr
      refine ⟨hi,?_⟩
      rcases hi with h|h
      · rw [h,hl h]
      · rw [h,hr h]
    have avoid (b j : ℕ) : ∀ᶠ i in atTop, col i=j → len i ≠ b := by
      by_cases h : 1 ≤ b ∧ K ≤ j ∧ 0 < w.words b j
      · have h₀ := w.weighted_three_cutoff_bound hp u K hK b j h.1 h.2.1 h.2.2
        filter_upwards [hg.eventually_lt_const h₀] with i hi
        intro he he'
        simp [he,he'] at hi
      · exact Eventually.of_forall fun i he he' => h (by simpa [he,he'] using hs i)
    refine ⟨hmin,tendsto_atTop.2 ?_⟩
    intro b
    induction b with
    | zero => exact Eventually.of_forall (fun _ => Nat.zero_le _)
    | succ b ih =>
      filter_upwards [ih,hpair,avoid b K,avoid b (K+1)] with i hi h hl hr
      have hne := h.elim hl hr
      omega
  · rintro ⟨hc,hlen⟩
    intro U hU
    have good (j : ℕ) (hj : 1 ≤ j) : ∀ᶠ i in atTop,
        column w.model (w.correction u) j = w.best u K → w.gap u (len i) j ∈ U := by
      by_cases he : column w.model (w.correction u) j = w.best u K
      · have hh := (w.gap_tendsto u j hj).comp hlen
        rw [he] at hh
        filter_upwards [hh hU] with i hi
        exact fun _ => hi
      · exact Eventually.of_forall (fun _ h => (he h).elim)
    change ∀ᶠ i in atTop, w.gap u (len i) (col i) ∈ U
    filter_upwards [hc,good K hK,good (K+1) (by omega)] with i hi hl hr
    obtain ⟨h,he⟩ := hi
    rcases h with h|h
    · rw [h] at he ⊢
      exact hl he
    · rw [h] at he ⊢
      exact hr he

end Patterns.Weighted.Family
