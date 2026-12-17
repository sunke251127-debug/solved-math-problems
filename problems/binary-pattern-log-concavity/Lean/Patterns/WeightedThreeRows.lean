import Patterns.PathSupport
import Patterns.WeightedThreePhase
import Patterns.WeightedThreeThreshold

/-! All failures, including the zero-padded part of each row. -/

noncomputable section
namespace Patterns.Weighted.Family

variable (w : Family)

private theorem outside (hp : w.a+w.b=1) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hu : ¬ 0 < w.words n k) : w.words n (k+1) = 0 := by
  have h : ¬ 0 < w.words n (k+1) := by
    rw [w.weighted_three_support hp n (k+1) hn (by omega)]
    rw [w.weighted_three_support hp n k hn hk] at hu
    unfold index at *
    split_ifs at * <;> omega
  refine le_antisymm (not_lt.mp h) ?_
  rw [w.weighted_path_count hp n (k+1) hn (Or.inl (by omega))]
  exact w.pathLaw.entry_nn _ _ _

/-- Complete classification of strict reversals for every length, score and
weight. The comparison remains valid even at zero entries. -/
theorem weighted_three_reversal_iff (hp : w.a+w.b=1) (n k : ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    w.words n k^2 < w.words n (k-1)*w.words n (k+1) ↔
    k=1 ∧ w.base=true ∧ w.start=true ∧ 1/2 < w.z ∧ firstViolation w.z ≤ n := by
  constructor
  · intro hr
    have hu : 0 < w.words n k := by
      by_contra h
      rw [w.outside hp n k hn hk h,mul_zero] at hr
      exact hr.not_ge (sq_nonneg _)
    have ht : k=1 := by
      by_contra hh
      exact hr.asymm (w.weighted_three_tail hp n k hn (by omega) hu)
    have he : ¬ (w.base=true → w.start=true → w.z ≤ 1/2) :=
      fun h => hr.asymm ((w.weighted_three_all_lengths_iff hp).mpr h n k hn hk hu)
    push Not at he
    obtain ⟨hb,hs,hz⟩ := he
    subst k
    exact ⟨rfl,hb,hs,hz,(w.weighted_three_first_violation hp hb hs hz n hn).mp
      (sub_neg.mpr hr)⟩
  · rintro ⟨rfl,hb,hs,hz,ht⟩
    exact sub_neg.mp ((w.weighted_three_first_violation hp hb hs hz n hn).mpr ht)

/-- Ordinary log-concavity of the entire zero-padded row at length n. -/
theorem weighted_three_row_iff (hp : w.a+w.b=1) (n : ℕ) (hn : 1 ≤ n) :
    (∀ k : ℕ, 1 ≤ k → w.words n (k-1)*w.words n (k+1) ≤ w.words n k^2) ↔
    (w.base=true → w.start=true → 1/2 < w.z → n < firstViolation w.z) := by
  constructor
  · intro hr hb hs hz
    by_contra! ht
    exact ((w.weighted_three_reversal_iff hp n 1 hn le_rfl).mpr
      ⟨rfl,hb,hs,hz,ht⟩).not_ge (hr 1 le_rfl)
  · intro h k hk
    by_contra! hr
    obtain ⟨_,hb,hs,hz,ht⟩ := (w.weighted_three_reversal_iff hp n k hn hk).mp hr
    exact (h hb hs hz).not_ge ht

end Patterns.Weighted.Family
