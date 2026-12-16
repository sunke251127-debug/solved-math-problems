import Patterns.SwitchClassification
import Patterns.SwitchParity
import Patterns.SwitchExtremizers
import Patterns.PathSupport

/-! Any minimizing column beats every nonminimizer simultaneously at
sufficiently large lengths. Only the two possible tied columns remain. -/

noncomputable section
namespace Patterns.Weighted.Family
open Filter Topology

variable (w : Family)

theorem eventual_winner (hp : w.a+w.b=1)
    (u : Bool) (hw : 0 < w.z ∨ 0 < w.correction u)
    (K j : ℕ) (hK : 1 ≤ K) (hj : w.minimizing u K j) :
    ∀ᶠ n in atTop, 0 < w.words n j ∧
      ∀ k, K ≤ k → 0 < w.words n k → ¬w.minimizing u K k →
        w.gap u n j < w.gap u n k := by
  have hj' : 1 ≤ j := by have := hj.1; omega
  have hg : Tendsto (fun n => w.gap u n j) atTop (𝓝 (w.best u K)) := by
    rw [← hj.2]
    exact w.gap_tendsto u j hj'
  have small (k : ℕ) (hk : K ≤ k) :
      ∀ᶠ n in atTop, ¬w.minimizing u K k →
        w.gap u n j < column w.model (w.correction u) k := by
    by_cases h : w.minimizing u K k
    · exact Eventually.of_forall fun _ he => (he h).elim
    have hne := mt (w.minimizing_iff u hw K k hK hk).mp h
    have hs := ((w.best_isLeast u K hK).2 ⟨k,hk,rfl⟩).lt_of_ne (Ne.symm hne)
    exact (hg.eventually_lt_const hs).mono (fun _ hn _ => hn)
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (j+w.model.degreeShift+w.index j),
    hg.eventually_lt_const (w.best_strict_two u hw K hK),
    small K le_rfl,small (K+1) (by omega)] with n hn hi hgap hl hr
  constructor
  · rw [w.weighted_three_support hp n j hn hj']
    unfold index at *
    split <;> omega
  · intro k hk hu he
    by_cases ht : K+2 ≤ k
    · exact hgap.trans (w.weighted_three_cutoff_bound hp u (K+2) (by omega) n k hn ht hu)
    have h := w.weighted_three_column_bound hp u n k hn (by omega) hu
    rcases (show k=K ∨ k=K+1 by omega) with e|e
    · rw [e] at h he ⊢
      exact (hl he).trans h
    · rw [e] at h he ⊢
      exact (hr he).trans h

/-- At rational weights, the shifted family also has an eventual unique
winner on the original scale. -/
theorem descending_eventual (hp : w.a+w.b=1)
    (hb : w.base=true) (hs : w.start=true)
    (K : ℕ) (hK : 1 ≤ K) (hq : ∃ q : ℚ, (q:ℝ)=w.z) :
    ∃ j, w.minimizing false K j ∧
      ∀ᶠ n in atTop, 0 < w.words n j ∧
        ∀ k, K ≤ k → 0 < w.words n k → k≠j → w.gap false n j < w.gap false n k := by
  have hc : 0 < w.correction false := by simp [correction,model,hb,hs]
  obtain ⟨j,⟨hj,hv⟩,hu⟩ := w.descending_rational_unique hb hs K hK hq
  have h := (w.minimizing_iff false (Or.inr hc) K j hK hj).mp hv
  refine ⟨j,h,?_⟩
  filter_upwards [w.eventual_winner hp false (.inr hc) K j hK h] with n hn
  exact ⟨hn.1,fun k hk hk' hne => hn.2 k hk hk' (fun he => hne (hu k ⟨hk,he.2⟩))⟩

end Patterns.Weighted.Family
