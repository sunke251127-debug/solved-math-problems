import Patterns.RunFamily
import Patterns.TwoRunReduction

/-! The same long-row theorem in the original integer notation.
This narrows the remaining finite problem without assuming its answer. -/

noncomputable section
namespace Patterns.TwoRun

private theorem sum_cast (n : ℕ) (f : List Bool → ℕ) :
    Weighted.sumWords n (fun x => (f x : ℝ)) = (wordSum n f : ℝ) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Weighted.sumWords, wordSum, ← ih]
    simp only [Nat.cast_add]

theorem weighted_unit (a b n k : ℕ) :
    Weighted.count true false a b 1 n k = (count a b n k : ℝ) := by
  cases n with
  | zero => simp [Weighted.count, count]
  | succ n =>
    rw [Weighted.count, count, ← sum_cast]
    simp [Weighted.mark, Weighted.block, score, factor]

private def original (a b : ℕ) (h : 2 ≤ a+b) : Weighted.Family :=
  ⟨true,false,a,b,by omega,1,zero_le_one,le_rfl⟩

private theorem original_mass (a b : ℕ) (h : 2 ≤ a+b) (k : ℕ) :
    Weighted.mass (original a b h).model (k+1) = (C (a+b) k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [Weighted.mass, Weighted.Family.model, original, C]
    | 1 => simp [Weighted.mass, Weighted.Family.model, original, C]
    | j+2 =>
      rw [Weighted.mass, C, ih (j+1) (by omega), ih j (by omega)]
      simp [original, Weighted.Family.model]

theorem long_integer (p n k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k)
    (hn : 1+2*p*k*(k+1) ≤ n) :
    C p k ^ 2 * (k+1) * (coeff p n (k-1) * coeff p n (k+1)) <
      k * C p (k-1) * C p (k+1) * coeff p n k ^ 2 := by
  let w := original p 0 hp
  have eq (l : ℕ) : w.words n l = (coeff p n l : ℝ) := by
    change Weighted.count true false (p+1) (0+1) 1 n l = _
    rw [weighted_unit, count_eq_coeff, Nat.add_zero]
  have hw (l : ℕ) : Weighted.mass w.model (l+w.model.rowShift) = (C p l : ℝ) :=
    original_mass p 0 hp l
  have h := w.long_strict hp n k hk hn
  rw [hw, hw, hw, eq, eq, eq, show w.model.degreeShift=0 by rfl, Nat.add_zero] at h
  exact_mod_cast h

theorem long_column_bound (a b n k : ℕ) (hp : 2 ≤ a+b) (hk : 1 ≤ k)
    (hn : 1+2*(a+b)*k*(k+1) ≤ n) :
    column (a+b) k < scaled (a+1) (b+1) n k := by
  have hi : 0 < coeff (a+b) n k := by
    rw [coeff_pos_iff _ _ _ hp]
    nlinarith [Nat.mul_le_mul_right k hp, Nat.zero_le ((a+b)*k^2)]
  rw [scaled_eq_gap, gap_gt_iff _ _ _ hk hi]
  exact long_integer _ _ _ hp hk hn

theorem long_cutoff_sInf (a b r : ℕ) (hp : 2 ≤ a+b) (hr : 1 ≤ r) :
    sInf {x : ℝ | ∃ n k : ℕ, 1+2*(a+b)*k*(k+1) ≤ n ∧ r ≤ k ∧
      0 < count (a+1) (b+1) n k ∧ x = scaled (a+1) (b+1) n k} = cutoff (a+b) r := by
  let j := firstOddAtLeast r
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n,hn,_,hi,_⟩ := larger_fails a b r hr _ (lt_add_one _) (1+2*(a+b)*j*(j+1))
    exact ⟨_,n,j,hn,le_firstOddAtLeast r,hi,rfl⟩
  · rintro x ⟨n,k,hn,hk,_,rfl⟩
    exact (cutoff_le_column _ _ _ hr hk).trans
      (long_column_bound a b n k hp (hr.trans hk) hn).le
  · intro c hc
    obtain ⟨n,hn,_,hi,h⟩ := larger_fails a b r hr _ hc (1+2*(a+b)*j*(j+1))
    exact ⟨_,⟨n,j,hn,le_firstOddAtLeast r,hi,rfl⟩,h⟩

theorem remaining_middle_iff :
    (∀ a b n k : ℕ, 1 ≤ n → 1 ≤ k → 0 < count (a+1) (b+1) n k →
      column (a+b) k < scaled (a+1) (b+1) n k) ↔
    (∀ p n k : ℕ, 2 ≤ p → p+2 ≤ n → 1 ≤ k → 2*k+3 ≤ n →
      n ≤ 2*p*k*(k+1) →
      C p k ^ 2 * (k+1) * (coeff p n (k-1) * coeff p n (k+1)) <
        k * C p (k-1) * C p (k+1) * coeff p n k ^ 2) := by
  rw [remaining_iff]
  constructor
  · exact fun h p n k hp hn hk hi _ => h p n k hp hn hk hi
  · intro h p n k hp hn hk hi
    by_cases hh : n ≤ 2*p*k*(k+1)
    · exact h p n k hp hn hk hi hh
    · exact long_integer _ _ _ hp hk (by omega)

end Patterns.TwoRun
