import Patterns.PathBound
import Patterns.PathCorrection
import Patterns.PathWords

/-! All eight length-three pairs at every real hit weight in [0,1],
for the original scale and the polynomial-degree scale. -/

noncomputable section
namespace Patterns.Weighted.Family

variable (w : Family)

private theorem degree_bounds (k : ℕ) :
    w.index k ≤ k+w.model.degreeShift+2 ∧ k+w.model.degreeShift ≤ w.index k+1 := by
  unfold index
  simp only [model, offset]
  cases w.base <;> cases w.start <;> simp <;> omega

private theorem path_multiplier (useDegree : Bool) (k : ℕ) :
    scale (w.correction useDegree) k * (((k+w.model.degreeShift : ℕ) : ℝ)+1) =
      (if useDegree then (k : ℝ)+w.model.degreeShift else k) + 1 := by
  unfold correction scale
  cases useDegree
  · simp only [Bool.false_eq_true, if_false, Nat.cast_add]
    rw [show (k : ℝ)+w.model.degreeShift+1=(k : ℝ)+1+w.model.degreeShift by ring,
        div_mul_cancel₀ _ (by positivity)]
  · simp [div_self (show (k : ℝ)+1 ≠ 0 by positivity)]

private theorem path_shape (k : ℕ) :
    w.pathLaw.c=w.pathLaw.z ∨ k+w.model.degreeShift+1 ≤ w.index k := by
  by_cases h : w.offset=0
  · left
    simp [pathLaw,h]
  · right
    unfold index
    cases hb : w.base <;> cases hs : w.start <;>
      simp [model, offset, hb, hs] at h ⊢

/-- Retain the finite-length improvement at every supported long path
of the eight length-three pairs, including zero weight and the endpoint. -/
theorem weighted_three_correction (hp : w.a+w.b=1) (useDegree : Bool)
    (n k e : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hu : 0 < w.words n k)
    (hr : 9 ≤ w.index k) (he : n=(w.index k+1)/2+(k+w.model.degreeShift)+e) :
    column w.model (w.correction useDegree) k +
        scale (w.correction useDegree) k * (((k:ℝ)+w.model.degreeShift-4)/((e:ℝ)+1)) ≤
      w.gap useDegree n k := by
  have hs : 1 ≤ k+w.model.degreeShift := by omega
  rw [w.weighted_path_count hp n k hn (Or.inl hs)] at hu
  have h := w.degree_bounds k
  have hN := w.pathLaw.entry_range _ _ _ hs hu
  have h₀ : w.index (k-1) ≤ n := by
    rw [show w.index (k-1)=w.index k-1 by unfold index; omega]
    omega
  have hmat := w.pathLaw.corrected_gap n (w.index k) (k+w.model.degreeShift) e
    hr hs h.1 h.2 (w.path_shape k) he hu
  have hc : 0 < scale (w.correction useDegree) k := by
    unfold scale correction
    split <;> positivity
  have hv := mul_le_mul_of_nonneg_left hmat hc.le
  rw [mul_add,← mul_assoc _ (_+1) (1-_), path_multiplier] at hv
  rw [column, w.weighted_path_gamma hp k hk, gap,
    w.weighted_path_count hp n (k-1) hn (Or.inr h₀),
    w.weighted_path_count hp n (k+1) hn (Or.inl (by omega)),
    w.weighted_path_count hp n k hn (Or.inl hs),
    show w.index (k-1) = w.index k - 1 by unfold index; omega,
    show w.index (k+1) = w.index k + 1 by unfold index; omega,
    show k-1+w.model.degreeShift = k+w.model.degreeShift-1 by omega,
    show k+1+w.model.degreeShift = k+w.model.degreeShift+1 by omega]
  simpa only [Nat.cast_add] using hv

/-- The sharp finite gap along all four diagonals, including zero weight. -/
theorem weighted_three_column_bound (hp : w.a+w.b=1) (useDegree : Bool)
    (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hu : 0 < w.words n k) :
    column w.model (w.correction useDegree) k < w.gap useDegree n k := by
  have hs : 1 ≤ k+w.model.degreeShift := by omega
  rw [w.weighted_path_count hp n k hn (Or.inl hs)] at hu
  have h := w.degree_bounds k
  have hN := w.pathLaw.entry_range _ _ _ hs hu
  have h₀ : w.index (k-1) ≤ n := by
    rw [show w.index (k-1)=w.index k-1 by unfold index; omega]
    omega
  have hmat := w.pathLaw.path_gap n (w.index k) (k+w.model.degreeShift)
    (by unfold index; omega) hs h.1 h.2 (w.path_shape k) hu
  have hc : 0 < scale (w.correction useDegree) k := by
    unfold scale correction
    split <;> positivity
  have hv := mul_lt_mul_of_pos_left hmat hc
  rw [← mul_assoc, path_multiplier] at hv
  rw [column, w.weighted_path_gamma hp k hk, gap,
    w.weighted_path_count hp n (k-1) hn (Or.inr h₀),
    w.weighted_path_count hp n (k+1) hn (Or.inl (by omega)),
    w.weighted_path_count hp n k hn (Or.inl hs),
    show w.index (k-1) = w.index k - 1 by unfold index; omega,
    show w.index (k+1) = w.index k + 1 by unfold index; omega,
    show k-1+w.model.degreeShift = k+w.model.degreeShift-1 by omega,
    show k+1+w.model.degreeShift = k+w.model.degreeShift+1 by omega]
  simpa only [Nat.cast_add] using hv

theorem weighted_three_cutoff_bound (hp : w.a+w.b=1) (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) (n k : ℕ) (hn : 1 ≤ n) (hk : K ≤ k) (hu : 0 < w.words n k) :
    w.best useDegree K < w.gap useDegree n k := by
  have h := w.best_isLeast useDegree K hK
  exact lt_of_le_of_lt (h.2 ⟨k, hk, rfl⟩)
    (w.weighted_three_column_bound hp useDegree n k hn (by omega) hu)

theorem weighted_three_uniform_iff (hp : w.a+w.b=1) (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) (x : ℝ) :
    (∀ n k : ℕ, 1 ≤ n → K ≤ k → 0 < w.words n k → x < w.gap useDegree n k)
      ↔ x ≤ w.best useDegree K := by
  constructor
  · intro hb
    by_contra! hx
    obtain ⟨n,k,hn,_,hk,hu,hs⟩ := w.larger_fails useDegree K hK x hx 0
    exact (hb n k hn (by omega) hu).asymm hs
  · intro hx n k hn hk hu
    exact hx.trans_lt (w.weighted_three_cutoff_bound hp useDegree K hK n k hn hk hu)

/-- The exact infimum, starting from literal counts of words ending in one. -/
theorem weighted_three_sInf (hp : w.a+w.b=1) (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ K ≤ k ∧ 0 < w.words n k ∧
      x = w.gap useDegree n k} = w.best useDegree K := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,k,hn,_,hk,hu,_⟩ := w.larger_fails useDegree K hK (w.best useDegree K+1)
      (by linarith) 0
    exact ⟨_, n, k, hn, by omega, hu, rfl⟩
  · rintro x ⟨n,k,hn,hk,hu,rfl⟩
    exact (w.weighted_three_cutoff_bound hp useDegree K hK n k hn hk hu).le
  · intro x hx
    obtain ⟨n,k,hn,_,hk,hu,hs⟩ := w.larger_fails useDegree K hK x hx 0
    exact ⟨_, ⟨n,k,hn, by omega, hu, rfl⟩, hs⟩

end Patterns.Weighted.Family
