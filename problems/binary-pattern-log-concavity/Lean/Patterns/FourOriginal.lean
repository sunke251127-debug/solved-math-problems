import Patterns.FourFamily
import Patterns.FirstOriginal

/-! The new case in the original integer notation. In particular
the word 0011 and its two other splits all have the same sharp constants. -/

noncomputable section
namespace Patterns.TwoRun

private def four : Weighted.Family := ⟨true,false,2,0,by decide,1,zero_le_one,le_rfl⟩

private theorem four_mass (k : ℕ) : Weighted.mass four.model (k+1) = (C 2 k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => norm_num [Weighted.mass,Weighted.Family.model,four,C]
    | 1 => norm_num [Weighted.mass,Weighted.Family.model,four,C]
    | j+2 =>
      rw [Weighted.mass,C,ih (j+1) (by omega),ih j (by omega)]
      norm_num [four,Weighted.Family.model]

theorem four_integer (n k : ℕ) (hk : 1 ≤ k) (hi : 0 < coeff 2 n k) :
    C 2 k ^ 2 * (k+1) * (coeff 2 n (k-1) * coeff 2 n (k+1)) <
      k * C 2 (k-1) * C 2 (k+1) * coeff 2 n k ^ 2 := by
  have hn := (coeff_pos_iff 2 n k le_rfl).mp hi
  have eq (l : ℕ) : four.words n l = (coeff 2 n l : ℝ) := by
    change Weighted.count true false (2+1) (0+1) 1 n l = _
    rw [weighted_unit,count_eq_coeff,Nat.add_zero]
  have hw (l : ℕ) : Weighted.mass four.model (l+four.model.rowShift) = (C 2 l : ℝ) := four_mass l
  have h := four.weighted_four_strict rfl n k (by omega) hk (by rw [eq]; exact_mod_cast hi)
  rw [hw,hw,hw,eq,eq,eq,show four.model.degreeShift=0 by rfl,Nat.add_zero] at h
  exact_mod_cast h

theorem through_four_column_bound (a b n k : ℕ) (hp : a+b ≤ 2) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hi : 0 < count (a+1) (b+1) n k) :
    column (a+b) k < scaled (a+1) (b+1) n k := by
  rcases hp.eq_or_lt with h|h
  · rw [count_eq_coeff,h] at hi
    rw [scaled_eq_gap,h,gap_gt_iff _ _ _ hk hi]
    exact four_integer n k hk hi
  exact small_column_bound _ _ _ _ (by omega) hn hk hi

theorem through_four_cutoff (a b n k r : ℕ) (hp : a+b ≤ 2) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hk : r ≤ k) (hi : 0 < count (a+1) (b+1) n k) :
    cutoff (a+b) r < scaled (a+1) (b+1) n k :=
  (cutoff_le_column _ _ _ hr hk).trans_lt (through_four_column_bound _ _ _ _ hp hn (hr.trans hk) hi)

theorem through_four_sInf (a b r : ℕ) (hp : a+b ≤ 2) (hr : 1 ≤ r) :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ r ≤ k ∧ 0 < count (a+1) (b+1) n k ∧
      x = scaled (a+1) (b+1) n k} = cutoff (a+b) r := by
  let j := firstOddAtLeast r
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,_,hn,hi,_⟩ := larger_fails a b r hr _ (lt_add_one _) 0
    exact ⟨_,n,j,hn,le_firstOddAtLeast r,hi,rfl⟩
  · rintro x ⟨n,k,hn,hk,hi,rfl⟩
    exact (through_four_cutoff _ _ _ _ _ hp hn hr hk hi).le
  · intro c hc
    obtain ⟨n,_,hn,hi,h⟩ := larger_fails a b r hr _ hc 0
    exact ⟨_,⟨n,j,hn,le_firstOddAtLeast r,hi,rfl⟩,h⟩

theorem remaining_after_four_iff :
    (∀ a b n k : ℕ, 1 ≤ n → 1 ≤ k → 0 < count (a+1) (b+1) n k →
      column (a+b) k < scaled (a+1) (b+1) n k) ↔
    (∀ p n k : ℕ, 3 ≤ p → p+2 ≤ n → 2 ≤ k → 2*k+3 ≤ n →
      n ≤ 2*p*k*(k+1) →
      C p k ^ 2 * (k+1) * (coeff p n (k-1) * coeff p n (k+1)) <
        k * C p (k-1) * C p (k+1) * coeff p n k ^ 2) := by
  rw [remaining_after_first_iff]
  constructor
  · exact fun h p n k hp hn hk hi ht => h p n k (by omega) hn hk hi ht
  · intro h p n k hp hn hk hi ht
    rcases hp.eq_or_lt with h2|h2
    · subst p
      exact four_integer n k (by omega) ((coeff_pos_iff 2 n k le_rfl).mpr (by omega))
    exact h p n k h2 hn hk hi ht

end Patterns.TwoRun
