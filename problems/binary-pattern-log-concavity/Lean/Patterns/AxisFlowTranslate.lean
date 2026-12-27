import Patterns.AxisFlowBoundary

/-!
# A shift in the kernel removes the same number of letters

Transport the identities to varying word lengths before
taking logarithmic derivatives. If the entire remaining
length has been consumed, a positive free degree still
forces a zero coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

theorem move (p n s r a b : ℕ) (z : ℝ) :
    main p (n+b) s r (a+b) z = main p n s r a z := by
  have hh (u : ℕ) : shifted (n+b) s (u+b) = shifted n s u := by
    simp [shifted,show n+b-(u+b)=n-u by omega]
  have hc (i j : ℕ) : i+b+j+1=i+j+1+b := by omega
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => exact hh a
    | 1 => simp only [main,hc,hh]
    | j+2 =>
      simp only [main,hc,show a+b+p=a+p+b by omega,ih j (by omega),ih (j+1) (by omega)]

theorem move_mark (p n s r a b : ℕ) (z : ℝ) :
    marked p (n+b) s r (a+b) z = marked p n s r a z := by
  have he := funext (move p n s r a b)
  have hd := mark_deriv p (n+b) s r (a+b) z
  rw [he] at hd
  exact hd.unique (mark_deriv p n s r a z)

theorem move_singles (p n s r a b : ℕ) (z : ℝ) :
    singles p (n+b) s r (a+b) z = singles p n s r a z := by
  rw [singles,move,move_mark,singles]

theorem no_space (p n s r a : ℕ) (z : ℝ) (hs : 0 < s) (h : n ≤ a) :
    main p n s r a z = 0 := by
  have hh (u : ℕ) (hu : n ≤ u) : shifted n s u = 0 := by
    unfold shifted
    split
    · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
    rfl
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => exact hh _ h
    | 1 =>
      rw [main]
      exact sum_eq_zero fun i _ => hh _ (by omega)
    | j+2 =>
      rw [main,ih j (by omega) (a+p) (by omega),mul_zero,add_zero]
      exact sum_eq_zero fun i _ => ih (j+1) (by omega) _ (by omega)

theorem short_mark (p n s r a : ℕ) (z : ℝ) (hs : 0 < s) (h : n ≤ a+p) :
    marked p n s r a z = 0 := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 | 1 => rfl
    | j+2 =>
      rw [marked,no_space _ _ _ _ _ _ hs h,ih j (by omega) (a+p) (by omega),
        mul_zero,zero_add,add_zero]
      exact sum_eq_zero fun i _ => ih (j+1) (by omega) _ (by omega)

end Patterns.Weighted.AxisFlow
