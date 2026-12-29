import Patterns.FourRecurrence

/-! Monicity, degree and the trace of the shifted continuant. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

open scoped ComplexConjugate
namespace Law
variable {Z : ℝ} (w : Law Z)

theorem monic_degree (r : ℕ) : (w.P r).Monic ∧ (w.P r).natDegree=w.depth r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 =>
      cases h : w.e
      · simp [P,depth,h]
      · simpa [P,depth,h] using
          And.intro (monic_X_sub_C (1:ℂ)) (natDegree_X_sub_C (1:ℂ))
    | 1 =>
      have h₀ := ih 0 (by omega)
      have he := natDegree_X_mul h₀.1.ne_zero
      have hs : (C (w.e.toNat:ℂ)).natDegree < (X*w.P 0).natDegree := by
        rw [natDegree_C,he]; omega
      rw [P,natDegree_add_eq_left_of_natDegree_lt hs,he,h₀.2]
      exact ⟨(monic_X.mul h₀.1).add_of_left (degree_lt_degree hs),by unfold depth; omega⟩
    | j+2 =>
      have h₁ := ih (j+1) (by omega)
      have he := natDegree_X_mul h₁.1.ne_zero
      have hs : (C (w.z:ℂ)*w.P j).natDegree < (X*w.P (j+1)).natDegree := by
        apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
        rw [he,h₁.2,(ih j (by omega)).2]
        unfold depth
        omega
      rw [P,natDegree_add_eq_left_of_natDegree_lt hs,he,h₁.2]
      exact ⟨(monic_X.mul h₁.1).add_of_left (degree_lt_degree hs),by unfold depth; omega⟩

theorem trace (r : ℕ) : (w.P r).nextCoeff = -(w.e.toNat:ℂ) := by
  induction r with
  | zero =>
    rw [nextCoeff,(w.monic_degree _).2]
    cases h : w.e <;> simp [P,h,depth,coeff_X,coeff_one]
  | succ r ih =>
    rw [nextCoeff,(w.monic_degree _).2] at ih ⊢
    cases r with
    | zero =>
      cases h : w.e <;> simp [depth,h,P,coeff_X_mul,coeff_one,coeff_X]
    | succ j =>
      have he : (C (w.z:ℂ)*w.P j).natDegree < w.depth (j+2)-1 := by
        apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
        rw [(w.monic_degree _).2]
        unfold depth
        omega
      rw [if_neg (show w.depth (j+2) ≠ 0 by unfold depth; omega),P,coeff_add,
        coeff_eq_zero_of_natDegree_lt he,add_zero,
        show w.depth (j+2)-1=w.depth (j+1)-1+1 by unfold depth; omega,coeff_X_mul]
      rwa [if_neg (show w.depth (j+1) ≠ 0 by unfold depth; omega)] at ih

theorem roots_card (r : ℕ) : (w.P r).roots.card=w.depth r :=
  (IsAlgClosed.splits (w.P r)).natDegree_eq_card_roots.symm.trans (w.monic_degree r).2

theorem roots_conj (r : ℕ) : (w.P r).roots.map conj=(w.P r).roots := by
  have hh := (IsAlgClosed.splits (w.P r)).roots_map (starRingEnd ℂ)
  rwa [w.real_poly,eq_comm] at hh

theorem roots_trace (r : ℕ) : ((w.P r).roots.map Complex.re).sum ≤ 1 := by
  have ht := (IsAlgClosed.splits (w.P r)).nextCoeff_eq_neg_sum_roots_of_monic
    (w.monic_degree r).1
  rw [w.trace,neg_inj] at ht
  change ((w.P r).roots.map Complex.reLm).sum ≤ 1
  rw [← map_multiset_sum,← ht]
  cases h : w.e <;> simp

end Law

end Patterns.Four
