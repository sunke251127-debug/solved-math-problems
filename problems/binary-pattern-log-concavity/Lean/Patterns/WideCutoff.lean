import Patterns.WidePair
import Patterns.ResAlternation

/-! Four retained columns always suffice for the fixed-column problem.
This is an obstruction for the finite problem, even after a length cutoff. -/

noncomputable section
namespace Patterns.Weighted.Family
open Filter Topology
variable {Z : ℝ} (w : Family Z)

def fourBest (useDegree : Bool) (K : ℕ) : ℝ :=
  min (w.best useDegree K) (w.best useDegree (K+2))

theorem four_le (useDegree : Bool) (K k : ℕ) (hK : 1 ≤ K) (hk : K ≤ k) :
    w.fourBest useDegree K ≤ column w.model (w.correction useDegree) k := by
  rcases eq_or_lt_of_le hk with h|h
  · subst k; exact (min_le_left _ _).trans (min_le_left _ _)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h'|h'
  · subst k; exact (min_le_left _ _).trans (min_le_right _ _)
  exact (min_le_right _ _).trans (w.wide_le useDegree (K+2) k (by omega)
    (by omega) (.inl (by omega)))

theorem four_eq_first (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) (hl : w.pairRange K) :
    w.fourBest useDegree K = w.best useDegree K := by
  exact min_eq_left (le_min (w.wide_le useDegree K (K+2) hK (by omega) hl)
    (w.wide_le useDegree K (K+2+1) hK (by omega) hl))

theorem four_candidate (useDegree : Bool) (K : ℕ) :
    ∃ k, K ≤ k ∧ k ≤ K+3 ∧ column w.model (w.correction useDegree) k = w.fourBest useDegree K := by
  let f := column w.model (w.correction useDegree)
  have two (j : ℕ) : ∃ k, j ≤ k ∧ k ≤ j+1 ∧ f k = w.best useDegree j := by
    rcases le_total (f j) (f (j+1)) with h|h
    · exact ⟨j,le_rfl,by omega,(min_eq_left h).symm⟩
    · exact ⟨j+1,by omega,le_rfl,(min_eq_right h).symm⟩
  rcases le_total (w.best useDegree K) (w.best useDegree (K+2)) with h|h
  · obtain ⟨k,hk,hu,he⟩ := two K
    exact ⟨k,hk,by omega,he.trans (min_eq_left h).symm⟩
  · obtain ⟨k,hk,hu,he⟩ := two (K+2)
    exact ⟨k,by omega,by omega,he.trans (min_eq_right h).symm⟩

theorem four_isLeast (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    IsLeast {v : ℝ | ∃ k, K ≤ k ∧ column w.model (w.correction useDegree) k = v}
      (w.fourBest useDegree K) := by
  obtain ⟨k,hk,_,he⟩ := w.four_candidate useDegree K
  refine ⟨⟨k,hk,he⟩,?_⟩
  rintro v ⟨j,hj,rfl⟩
  exact w.four_le useDegree K j hK hj

theorem wide_isLeast (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) (hl : w.pairRange K) :
    IsLeast {v : ℝ | ∃ k, K ≤ k ∧ column w.model (w.correction useDegree) k = v}
      (w.best useDegree K) :=
  w.four_eq_first useDegree K hK hl ▸ w.four_isLeast useDegree K hK

theorem four_limit (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    ∃ k, K ≤ k ∧ k ≤ K+3 ∧
      Tendsto (fun n => w.gap useDegree n k) atTop (𝓝 (w.fourBest useDegree K)) := by
  obtain ⟨k,hk,hu,he⟩ := w.four_candidate useDegree K
  exact ⟨k,hk,hu,he ▸ w.gap_tendsto useDegree k (hK.trans hk)⟩

theorem four_fails (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) {x : ℝ}
    (hx : w.fourBest useDegree K < x) :
    ∃ k, K ≤ k ∧ k ≤ K+3 ∧ ∀ᶠ n in atTop, 0 < w.words n k ∧ w.gap useDegree n k < x := by
  obtain ⟨k,hk,hu,he⟩ := w.four_limit useDegree K hK
  exact ⟨k,hk,hu,(w.supported_eventually k).and (he.eventually_lt_const hx)⟩

end Patterns.Weighted.Family
