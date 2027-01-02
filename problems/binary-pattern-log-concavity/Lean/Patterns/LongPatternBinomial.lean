import Patterns.WeightedLimit

/-!
# Relative changes of a shifted binomial

The guarded zero column is included. The multiple n in front
is essential when the word length grows much faster than the
pattern length. No lower bound on the binomial is used.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern

variable {n s p a b M : ℕ}

theorem shift_nonnegative (n s a : ℕ) : 0 ≤ shifted n s a := by
  unfold shifted
  split <;> positivity

theorem shift_anti (n s : ℕ) : Antitone (shifted n s) := by
  intro a b hab
  unfold shifted
  split_ifs with ha hb
  · exact_mod_cast Nat.choose_le_choose s (Nat.sub_le_sub_left hab n)
  · omega
  · positivity
  exact le_rfl

theorem choose_difference (n k p : ℕ) :
    n.choose (k+1) ≤ (n-p).choose (k+1) + p * (n-1).choose k := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hh : (n-p).choose (k+1) ≤ (n-(p+1)).choose (k+1) + (n-1).choose k := by
      cases he : n-p with
      | zero => simp
      | succ i =>
        have hi : i ≤ n-1 := by omega
        rw [show n-(p+1)=i by omega,Nat.choose_succ_succ]
        have := Nat.choose_le_choose k hi
        simp only [Nat.succ_eq_add_one]
        omega
    rw [Nat.succ_mul]
    omega

theorem choose_relative (n s p : ℕ) :
    ((n:ℝ) - s*(p:ℝ)) * n.choose s ≤ n * ((n-p).choose s:ℝ) := by
  cases s with
  | zero => simp
  | succ k =>
    cases n with
    | zero => simp
    | succ m =>
      have h : ((m+1).choose (k+1):ℝ) ≤ ((m+1-p).choose (k+1):ℝ) +
          p * (m.choose k:ℝ) := by
        exact_mod_cast choose_difference (m+1) k p
      have hh : ((m+1:ℕ):ℝ) * (m.choose k:ℝ) =
          ((m+1).choose (k+1):ℝ) * ((k+1:ℕ):ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m k
      linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (m+1)),
        congrArg (fun x : ℝ => (p:ℝ)*x) hh]

theorem shift_relative (hb : b ≤ a+p) (n s : ℕ) :
    ((n:ℝ) - a - ((s:ℝ)+1)*p) * shifted n s a ≤ n * shifted n s b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shift_anti n s hb) (Nat.cast_nonneg _))
  rcases le_or_gt (a+p) n with h|h
  · have ha : a ≤ n := by omega
    rw [shifted,shifted,if_pos ha,if_pos h,← Nat.sub_sub]
    have he := choose_relative (n-a) s p
    rw [Nat.cast_sub ha] at he
    linarith only [he,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p)
      (Nat.cast_nonneg (α:=ℝ) ((n-a).choose s)),mul_nonneg (Nat.cast_nonneg (α:=ℝ) a)
      (Nat.cast_nonneg (α:=ℝ) ((n-a-p).choose s))]
  have hi : (n:ℝ) < a + (p:ℝ) := by exact_mod_cast h
  have hh : (n:ℝ) - a - ((s:ℝ)+1)*p ≤ 0 := by
    linarith only [hi,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (Nat.cast_nonneg (α:=ℝ) p)]
  exact (mul_nonpos_of_nonpos_of_nonneg hh (shift_nonnegative _ _ _)).trans
    (mul_nonneg (Nat.cast_nonneg _) (shift_nonnegative _ _ _))

theorem shift_scaled (ha : a ≤ M*p) (hb : b ≤ a+p) (hs : s+1 ≤ M) (n : ℕ) :
    ((n:ℝ) - 2*M*p) * shifted n s a ≤ n * shifted n s b := by
  have h₁ : (a:ℝ) ≤ M*(p:ℝ) := by exact_mod_cast ha
  have h₂ : (s:ℝ)+1 ≤ M := by exact_mod_cast hs
  exact (mul_le_mul_of_nonneg_right (by
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) p)])
    (shift_nonnegative _ _ _)).trans (shift_relative hb n s)

end Patterns.Weighted.LongPattern
