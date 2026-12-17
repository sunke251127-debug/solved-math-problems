import Patterns.StripAll
import Patterns.StripEquivalent
import Patterns.FirstBound
import Patterns.FourFamily
import Patterns.WeightedThreeAll

/-! Arbitrary two-run lengths in all four orientations, including
zero and unit hit weights. Both scales start from the literal word count. -/

noncomputable section
namespace Patterns.Weighted.Family

variable (w : Family)

theorem all_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hu : 0 < w.words n k) :
    w.StrictAt n k := by
  rcases w.hp.eq_or_lt with h|h
  · exact (w.strict_iff true n k hk hu).mpr (w.weighted_three_column_bound h.symm true n k hn hk hu)
  rcases (show 2 ≤ w.a+w.b from h).eq_or_lt with hp|hp
  · exact w.weighted_four_strict hp.symm n k hn hk hu
  rcases hk.eq_or_lt with he|he
  · subst k
    exact (w.strict_iff true n 1 le_rfl hu).mpr (w.first_bound true n hn hu)
  rcases le_or_gt (w.longStart k) n with ht|ht
  · exact w.long_strict (by omega) n k hk ht
  rcases (LongRow.words_support w (by omega) n (k+1) hn).1.eq_or_lt with hy|hy
  · rw [StrictAt,← hy,mul_zero,mul_zero]
    exact mul_pos (mul_pos (mul_pos (by positivity) (mass_pos _ _)) (mass_pos _ _))
      (sq_pos_of_pos hu)
  exact w.window_target hp n k hn he ht hy (w.window hp n k hn he ht hy).complete

theorem all_column_bound (useDegree : Bool)
    (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hu : 0 < w.words n k) :
    column w.model (w.correction useDegree) k < w.gap useDegree n k :=
  (w.strict_iff useDegree n k hk hu).mp (w.all_strict n k hn hk hu)

theorem all_cutoff_bound (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) (n k : ℕ) (hn : 1 ≤ n) (hk : K ≤ k) (hu : 0 < w.words n k) :
    w.best useDegree K < w.gap useDegree n k := by
  have h := w.best_isLeast useDegree K hK
  exact lt_of_le_of_lt (h.2 ⟨k, hk, rfl⟩)
    (w.all_column_bound useDegree n k hn (by omega) hu)

theorem all_uniform_iff (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) (x : ℝ) :
    (∀ n k : ℕ, 1 ≤ n → K ≤ k → 0 < w.words n k → x < w.gap useDegree n k)
      ↔ x ≤ w.best useDegree K := by
  constructor
  · intro hb
    by_contra! hx
    obtain ⟨n,k,hn,_,hk,hu,hs⟩ := w.larger_fails useDegree K hK x hx 0
    exact (hb n k hn (by omega) hu).asymm hs
  · intro hx n k hn hk hu
    exact hx.trans_lt (w.all_cutoff_bound useDegree K hK n k hn hk hu)

/-- The exact infimum, starting from literal counts of words ending in one. -/
theorem all_sInf (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ K ≤ k ∧ 0 < w.words n k ∧
      x = w.gap useDegree n k} = w.best useDegree K := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,k,hn,_,hk,hu,_⟩ := w.larger_fails useDegree K hK (w.best useDegree K+1)
      (by linarith) 0
    exact ⟨_, n, k, hn, by omega, hu, rfl⟩
  · rintro x ⟨n,k,hn,hk,hu,rfl⟩
    exact (w.all_cutoff_bound useDegree K hK n k hn hk hu).le
  · intro x hx
    obtain ⟨n,k,hn,_,hk,hu,hs⟩ := w.larger_fails useDegree K hK x hx 0
    exact ⟨_, ⟨n,k,hn, by omega, hu, rfl⟩, hs⟩

end Patterns.Weighted.Family
