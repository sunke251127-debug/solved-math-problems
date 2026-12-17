import Patterns.AvoidBridge

/-! Sharp cutoffs on all finite rows at weight zero, from
the original literal weighted counts. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset Conv Length
local infixr:67 " ⊛ " => convolve

variable (w : Family)

theorem finite_column (useDegree : Bool) (n k : ℕ) (hk : 1 ≤ k)
    (hu : 0 < w.words n k) (hf : w.finiteCross n k) :
    column w.model (w.correction useDegree) k < w.gap useDegree n k := by
  have ht := hf.1
  have hv : 0 < (w.total n:ℝ)-((k:ℝ)+w.model.degreeShift) :=
    sub_pos.mpr (by exact_mod_cast ht)
  exact (lt_add_of_pos_right _ (div_pos (w.slopeFactor_pos useDegree k hk) hv)).trans_le
    (w.gap_margin useDegree n k hk hu hf)

theorem avoid_column_bound (hz : w.z=0) (useDegree : Bool)
    (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hu : 0 < w.words n k) :
    column w.model (w.correction useDegree) k < w.gap useDegree n k :=
  w.finite_column useDegree n k hk hu (w.avoid_cross hz n k hn hk hu)

theorem avoid_cutoff_bound (hz : w.z=0) (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) (n k : ℕ) (hn : 1 ≤ n) (hk : K ≤ k) (hu : 0 < w.words n k) :
    w.best useDegree K < w.gap useDegree n k := by
  have h := w.best_isLeast useDegree K hK
  exact lt_of_le_of_lt (h.2 ⟨k, hk, rfl⟩)
    (w.avoid_column_bound hz useDegree n k hn (by omega) hu)

theorem avoid_uniform_iff (hz : w.z=0) (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) (x : ℝ) :
    (∀ n k : ℕ, 1 ≤ n → K ≤ k → 0 < w.words n k → x < w.gap useDegree n k)
      ↔ x ≤ w.best useDegree K := by
  constructor
  · intro hb
    by_contra! hx
    obtain ⟨n,k,hn,_,hk,hu,hs⟩ := w.larger_fails useDegree K hK x hx 0
    exact (hb n k hn (by omega) hu).asymm hs
  · intro hx n k hn hk hu
    exact hx.trans_lt (w.avoid_cutoff_bound hz useDegree K hK n k hn hk hu)

/-- The exact infimum, starting from literal counts of words ending in one. -/
theorem avoid_sInf (hz : w.z=0) (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ K ≤ k ∧ 0 < w.words n k ∧
      x = w.gap useDegree n k} = w.best useDegree K := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,k,hn,_,hk,hu,_⟩ := w.larger_fails useDegree K hK (w.best useDegree K+1)
      (by linarith) 0
    exact ⟨_, n, k, hn, by omega, hu, rfl⟩
  · rintro x ⟨n,k,hn,hk,hu,rfl⟩
    exact (w.avoid_cutoff_bound hz useDegree K hK n k hn hk hu).le
  · intro x hx
    obtain ⟨n,k,hn,_,hk,hu,hs⟩ := w.larger_fails useDegree K hK x hx 0
    exact ⟨_, ⟨n,k,hn, by omega, hu, rfl⟩, hs⟩

end Patterns.Weighted.Family
