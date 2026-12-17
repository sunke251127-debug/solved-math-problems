import Patterns.StripFamily
import Patterns.FourOriginal

/-! All lengths in the original integer notation. In particular
the optimal constant depends only on the total extra length and cutoff. -/

noncomputable section
namespace Patterns.TwoRun

private def unitFamily (p : ℕ) (h : 2 ≤ p) : Weighted.Family :=
  ⟨true,false,p,0,by omega,1,zero_le_one,le_rfl⟩

private theorem unit_mass (p : ℕ) (h : 2 ≤ p) (k : ℕ) :
    Weighted.mass (unitFamily p h).model (k+1) = (C p k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [Weighted.mass,Weighted.Family.model,unitFamily,C]
    | 1 => simp [Weighted.mass,Weighted.Family.model,unitFamily,C]
    | j+2 =>
      rw [Weighted.mass,C,ih (j+1) (by omega),ih j (by omega)]
      simp [Weighted.Family.model,unitFamily]

theorem all_integer (p n k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) (hi : 0 < coeff p n k) :
    C p k ^ 2 * (k+1) * (coeff p n (k-1) * coeff p n (k+1)) <
      k * C p (k-1) * C p (k+1) * coeff p n k ^ 2 := by
  have hn := (coeff_pos_iff p n k hp).mp hi
  let w := unitFamily p hp
  have eq (l : ℕ) : w.words n l = (coeff p n l : ℝ) := by
    change Weighted.count true false (p+1) (0+1) 1 n l = _
    rw [weighted_unit,count_eq_coeff,Nat.add_zero]
  have hw (l : ℕ) : Weighted.mass w.model (l+w.model.rowShift) = (C p l : ℝ) := unit_mass p hp l
  have h := w.all_strict n k (by omega) hk (by rw [eq]; exact_mod_cast hi)
  rw [Weighted.Family.StrictAt,hw,hw,hw,eq,eq,eq,show w.model.degreeShift=0 by rfl,Nat.add_zero] at h
  exact_mod_cast h

theorem all_column_bound (a b n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hi : 0 < count (a+1) (b+1) n k) :
    column (a+b) k < scaled (a+1) (b+1) n k := by
  by_cases hp : a+b ≤ 1
  · exact small_column_bound _ _ _ _ hp hn hk hi
  rw [count_eq_coeff] at hi
  rw [scaled_eq_gap,gap_gt_iff _ _ _ hk hi]
  exact all_integer _ _ _ (by omega) hk hi

theorem all_cutoff (a b n k r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hk : r ≤ k) (hi : 0 < count (a+1) (b+1) n k) :
    cutoff (a+b) r < scaled (a+1) (b+1) n k :=
  (cutoff_le_column _ _ _ hr hk).trans_lt (all_column_bound _ _ _ _ hn (hr.trans hk) hi)

theorem all_sInf (a b r : ℕ) (hr : 1 ≤ r) :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ r ≤ k ∧ 0 < count (a+1) (b+1) n k ∧
      x = scaled (a+1) (b+1) n k} = cutoff (a+b) r := by
  let j := firstOddAtLeast r
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,_,hn,hi,_⟩ := larger_fails a b r hr _ (lt_add_one _) 0
    exact ⟨_,n,j,hn,le_firstOddAtLeast r,hi,rfl⟩
  · rintro x ⟨n,k,hn,hk,hi,rfl⟩
    exact (all_cutoff _ _ _ _ _ hn hr hk hi).le
  · intro c hc
    obtain ⟨n,_,hn,hi,h⟩ := larger_fails a b r hr _ hc 0
    exact ⟨_,⟨n,j,hn,le_firstOddAtLeast r,hi,rfl⟩,h⟩

end Patterns.TwoRun
