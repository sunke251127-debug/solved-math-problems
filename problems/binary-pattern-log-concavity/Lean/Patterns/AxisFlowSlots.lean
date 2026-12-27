import Patterns.AxisFlowKernel

/-!
# Shortening a free length by a whole block

The difference between two shifts of the higher binomial
degree equals a sum in the lower degree. The identity includes
shifts past the support and does not truncate to the positive
part of a row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

theorem initial_slot (n s a : ℕ) :
    shifted n (s+1) a = shifted n (s+1) (a+1) + shifted n s (a+1) := by
  rcases lt_trichotomy a n with h|h|h
  · unfold shifted
    simp only [if_pos h.le,if_pos (show a+1 ≤ n from h)]
    rw [show n-a=n-(a+1)+1 by omega,
      Nat.choose_succ_succ',Nat.cast_add]
    ring
  · subst a
    simp [shifted]
  simp [shifted,not_le.mpr h,show ¬a+1 ≤ n by omega]

theorem slot (p n s r a : ℕ) (z : ℝ) :
    main p n (s+1) r a z =
      main p n (s+1) r (a+1) z + main p n s r (a+1) z := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => exact initial_slot _ _ _
    | 1 =>
      simp only [main]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [initial_slot n s (a+i+1),show a+i+1+1=a+1+i+1 by omega]
    | j+2 =>
      rw [main,main,main,ih j (by omega) (a+p),show a+p+1=a+1+p by omega,mul_add,
        add_add_add_comm (∑ i ∈ range p, main p n (s+1) (j+1) (a+1+i+1) z),
        ← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [ih (j+1) (by omega) (a+i+1),show a+i+1+1=a+1+i+1 by omega]

theorem shift_sum (p n s r a u : ℕ) (z : ℝ) :
    main p n (s+1) r a z - main p n (s+1) r (a+u) z =
      ∑ i ∈ range u, main p n s r (a+i+1) z := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ,← ih,← Nat.add_assoc]
    linarith only [slot p n s r (a+u) z]

end Patterns.Weighted.AxisFlow
