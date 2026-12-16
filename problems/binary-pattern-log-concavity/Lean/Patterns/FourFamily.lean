import Patterns.FourWords

/-! All twelve pairs with a four-letter second pattern, both scales,
all real hit weights in the closed unit interval and all positive cutoffs. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset

variable (w : Family)

theorem weighted_four_strict (hp : w.a+w.b=2) (n k : ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hu : 0 < w.words n k) :
    mass w.model (k+w.model.rowShift)^2 * (((k+w.model.degreeShift:ℕ):ℝ)+1) *
        (w.words n (k-1) * w.words n (k+1)) <
    ((k+w.model.degreeShift:ℕ):ℝ) * mass w.model (k-1+w.model.rowShift) *
      mass w.model (k+1+w.model.rowShift) * w.words n k ^ 2 := by
  have hs : 1 ≤ k+w.model.degreeShift := by omega
  have hr : 1 ≤ k+w.model.rowShift := by omega
  have hv := w.weighted_four_count hp n (k+1) hn (.inl (by omega))
  have hp' : 0 ≤ w.words n (k+1) := hv.symm ▸ w.fourLaw.entry_nn _ _ _
  rcases hp'.eq_or_lt with he|he
  · rw [← he,mul_zero,mul_zero]
    exact mul_pos (mul_pos (mul_pos (by positivity) (mass_pos _ _)) (mass_pos _ _))
      (sq_pos_of_pos hu)
  rw [hv] at he
  have hlen := w.fourLaw.entry_range _ _ _ (by omega) he
  let j := k+w.model.rowShift-w.fourLaw.e.toNat
  have hh : w.fourLaw.e.toNat ≤ 1 := by cases w.fourLaw.e <;> decide
  let a : Four.Site := ⟨n-w.offset,j,k+w.model.degreeShift,hs,(w.four_shape k hk).1,
    (w.four_shape k hk).2,by unfold j; omega⟩
  have hj : a.r w.fourLaw=k+w.model.rowShift := Nat.sub_add_cancel (hh.trans hr)
  have ht := a.length_bound w.fourLaw
  rw [hj] at ht
  have hh' : 2*(k-1+w.model.rowShift) ≤ n-w.offset := by
    change 2*(k+w.model.rowShift) ≤ n-w.offset at ht
    omega
  rw [w.weighted_four_count hp n k hn (.inl hs)] at hu
  have had : 1 ≤ a.r w.fourLaw := hj.symm ▸ hr
  have hu' : 0 < w.fourLaw.entry a.n (a.r w.fourLaw) a.s := by rw [hj]; exact hu
  have hfin := a.strict w.fourLaw had hu'
  rw [hj] at hfin
  rw [w.weighted_four_count hp n (k-1) hn (.inr hh'),hv,
    w.weighted_four_count hp n k hn (.inl hs),w.four_mass hp,w.four_mass hp,w.four_mass hp,
    show k-1+w.model.rowShift=k+w.model.rowShift-1 by omega,
    show k+1+w.model.rowShift=k+w.model.rowShift+1 by omega,
    show k-1+w.model.degreeShift=k+w.model.degreeShift-1 by omega,
    show k+1+w.model.degreeShift=k+w.model.degreeShift+1 by omega]
  exact hfin

private theorem four_algebra (a b c x y z t : ℝ) (hb : 0 < b) (hy : 0 < y)
    (h : y^2*(t+1)*(a*c) < t*x*z*b^2) :
    1+t*(y^2-x*z)/y^2 < (t+1)*(1-a*c/b^2) := by
  field_simp
  linarith only [h]

theorem weighted_four_column_bound (hp : w.a+w.b=2) (useDegree : Bool)
    (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hu : 0 < w.words n k) :
    column w.model (w.correction useDegree) k < w.gap useDegree n k := by
  have hh := four_algebra _ _ _ _ _ _ _ hu (mass_pos w.model _)
    (w.weighted_four_strict hp n k hn hk hu)
  rw [Nat.cast_add] at hh
  unfold column gamma gap correction scale
  rw [det_eq w.model k hk]
  cases useDegree
  · simp only [Bool.false_eq_true, if_false]
    have hh' := mul_lt_mul_of_pos_left hh
      (show 0 < ((k:ℝ)+1)/((k:ℝ)+1+w.model.degreeShift) by positivity)
    rw [← mul_assoc, show (k:ℝ)+w.model.degreeShift+1 =
      (k:ℝ)+1+w.model.degreeShift by ring, div_mul_cancel₀ _ (by positivity)] at hh'
    exact hh'
  · simpa [div_self (show (k:ℝ)+1 ≠ 0 by positivity)] using hh

theorem weighted_four_cutoff_bound (hp : w.a+w.b=2) (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) (n k : ℕ) (hn : 1 ≤ n) (hk : K ≤ k) (hu : 0 < w.words n k) :
    w.best useDegree K < w.gap useDegree n k := by
  have h := w.best_isLeast useDegree K hK
  exact lt_of_le_of_lt (h.2 ⟨k, hk, rfl⟩)
    (w.weighted_four_column_bound hp useDegree n k hn (by omega) hu)

theorem weighted_four_uniform_iff (hp : w.a+w.b=2) (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) (x : ℝ) :
    (∀ n k : ℕ, 1 ≤ n → K ≤ k → 0 < w.words n k → x < w.gap useDegree n k)
      ↔ x ≤ w.best useDegree K := by
  constructor
  · intro hb
    by_contra! hx
    obtain ⟨n,k,hn,_,hk,hu,hs⟩ := w.larger_fails useDegree K hK x hx 0
    exact (hb n k hn (by omega) hu).asymm hs
  · intro hx n k hn hk hu
    exact hx.trans_lt (w.weighted_four_cutoff_bound hp useDegree K hK n k hn hk hu)

/-- The exact infimum, starting from literal counts of words ending in one. -/
theorem weighted_four_sInf (hp : w.a+w.b=2) (useDegree : Bool)
    (K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ K ≤ k ∧ 0 < w.words n k ∧
      x = w.gap useDegree n k} = w.best useDegree K := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,k,hn,_,hk,hu,_⟩ := w.larger_fails useDegree K hK (w.best useDegree K+1)
      (by linarith) 0
    exact ⟨_, n, k, hn, by omega, hu, rfl⟩
  · rintro x ⟨n,k,hn,hk,hu,rfl⟩
    exact (w.weighted_four_cutoff_bound hp useDegree K hK n k hn hk hu).le
  · intro x hx
    obtain ⟨n,k,hn,_,hk,hu,hs⟩ := w.larger_fails useDegree K hK x hx 0
    exact ⟨_, ⟨n,k,hn, by omega, hu, rfl⟩, hs⟩

end Patterns.Weighted.Family
