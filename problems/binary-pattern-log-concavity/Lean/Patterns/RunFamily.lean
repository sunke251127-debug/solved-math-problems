import Patterns.RunLong
import Patterns.LongSupport
import Patterns.WeightedFamily

/-! A uniform finite inequality and the exact infimum on the quadratic
length region, directly from the four literal word statistics. -/

noncomputable section
namespace Patterns.Weighted.Family
variable (w : Family)

def longStart (k : ℕ) :=
  w.offset + 2*(w.a+w.b)*(k+w.model.degreeShift)*(k+w.model.degreeShift+1)

private theorem words_row (n k : ℕ) (hn : 1 ≤ n) :
    w.words n k =
      row w.model (w.a+w.b) (k+w.model.degreeShift) (n-w.offset) (k+w.model.rowShift) 0 := by
  have ho : w.offset ≤ n := by unfold offset; split <;> omega
  rw [w.words_eq_entry _ _ hn, entry, row_shift, if_pos ho]

private theorem size (hp : 2 ≤ w.a+w.b) (n k : ℕ) (hk : 1 ≤ k)
    (hn : w.longStart k ≤ n) : 2*k+1 ≤ n := by
  let s := k+w.model.degreeShift
  have ht : 2*(w.a+w.b)*s*(s+1) ≤ n := (Nat.le_add_left _ w.offset).trans hn
  have hu := Nat.mul_le_mul_right s hp
  have h0 : k ≤ s := by dsimp [s]; omega
  nlinarith [Nat.zero_le ((w.a+w.b)*s^2)]

theorem long_positive (hp : 2 ≤ w.a+w.b) (n k : ℕ) (hk : 1 ≤ k)
    (hn : w.longStart k ≤ n) : 0 < w.words n k := by
  have h := w.size hp n k hk hn
  exact (LongRow.words_support w hp n k (by omega)).2.mpr (by split <;> omega)

theorem long_strict (hp : 2 ≤ w.a+w.b) (n k : ℕ) (hk : 1 ≤ k)
    (hn : w.longStart k ≤ n) :
    mass w.model (k+w.model.rowShift)^2 * (((k+w.model.degreeShift:ℕ):ℝ)+1) *
        (w.words n (k-1) * w.words n (k+1)) <
    ((k+w.model.degreeShift:ℕ):ℝ) * mass w.model (k-1+w.model.rowShift) *
      mass w.model (k+1+w.model.rowShift) * w.words n k ^ 2 := by
  let P : RunProcess := ⟨w.model,w.a+w.b,by simp [model],hp,
    by simp [model]; split <;> norm_num⟩
  have h := w.size hp n k hk hn
  have h0 : 1 ≤ n := by omega
  let j := k-1+w.model.rowShift
  let s := k-1+w.model.degreeShift
  have hrs : w.model.rowShift ≤ 1 := by unfold model; simp; split <;> omega
  have hds : w.model.degreeShift ≤ 1 := by unfold model; simp; split <;> omega
  have hj : j+1=k+w.model.rowShift := by unfold j; omega
  have hs : s+1=k+w.model.degreeShift := by unfold s; omega
  have hlen : 2*P.p*(s+1)*(s+2) ≤ n-w.offset := by
    rw [show s+2=s+1+1 by omega, hs]
    change 2*(w.a+w.b)*_ *_ ≤ _
    unfold longStart at hn
    omega
  have hh := P.row_strict (n-w.offset) j s (by omega) (by omega) hlen
  rw [show j+2=k+1+w.model.rowShift by omega,
    show s+2=k+1+w.model.degreeShift by omega, hj, hs] at hh
  rw [w.words_row n (k-1) h0, w.words_row n (k+1) h0, w.words_row n k h0]
  exact hh

private theorem finite_algebra (a b c x y z t : ℝ) (hb : 0 < b) (hy : 0 < y)
    (h : y^2*(t+1)*(a*c) < t*x*z*b^2) :
    1+t*(y^2-x*z)/y^2 < (t+1)*(1-a*c/b^2) := by
  field_simp
  linarith only [h]

theorem long_column (useDegree : Bool) (hp : 2 ≤ w.a+w.b)
    (n k : ℕ) (hk : 1 ≤ k) (hn : w.longStart k ≤ n) :
    column w.model (w.correction useDegree) k < w.gap useDegree n k := by
  have hh := finite_algebra _ _ _ _ _ _ _ (w.long_positive hp n k hk hn)
    (mass_pos w.model _) (w.long_strict hp n k hk hn)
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

theorem long_cutoff (useDegree : Bool) (hp : 2 ≤ w.a+w.b)
    (K n k : ℕ) (hK : 1 ≤ K) (hk : K ≤ k) (hn : w.longStart k ≤ n) :
    w.best useDegree K < w.gap useDegree n k :=
  ((w.best_isLeast useDegree K hK).2
    (show column w.model (w.correction useDegree) k ∈ _ from ⟨k,hk,rfl⟩)).trans_lt
      (w.long_column useDegree hp n k (hK.trans hk) hn)

private theorem near (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K)
    (z : ℝ) (hz : w.best useDegree K < z) :
    ∃ n k : ℕ, K ≤ k ∧ w.longStart k ≤ n ∧ w.gap useDegree n k < z := by
  obtain ⟨n,k,_,h,hk,_,hh⟩ :=
    w.larger_fails useDegree K hK z hz (max (w.longStart K) (w.longStart (K+1)))
  refine ⟨n,k,by omega,?_,hh⟩
  rcases hk with rfl | rfl <;> omega

theorem long_sInf (useDegree : Bool) (hp : 2 ≤ w.a+w.b) (K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ n k : ℕ, K ≤ k ∧ w.longStart k ≤ n ∧ x = w.gap useDegree n k} =
      w.best useDegree K := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact ⟨_,w.longStart K,K,le_rfl,le_rfl,rfl⟩
  · rintro x ⟨n,k,hk,hn,rfl⟩
    exact (w.long_cutoff useDegree hp K n k hK hk hn).le
  · intro z hz
    obtain ⟨n,k,hk,hn,hh⟩ := w.near useDegree K hK z hz
    exact ⟨_,⟨n,k,hk,hn,rfl⟩,hh⟩

end Patterns.Weighted.Family
