import Patterns.AxisFlowShortWalk

/-!
# Decay under a length shift

The binomial at distance t is bounded by a geometric
progression. This also holds when the shift leaves the
support or passes the end of the word.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Space Finset

variable {p s n r d a b i j t k l m : ℕ} {x y q z E L U : ℝ}

theorem short_step (hx : x ≤ 1) (h : (↑(n-a) : ℝ)*x ≤ d) :
    shifted n d (a+1) ≤ (1-x)*shifted n d a := by
  by_cases hs : n < a+1+d
  · rw [shift_zero hs]
    exact mul_nonneg (sub_nonneg.mpr hx) (LongPattern.shift_nonnegative _ _ _)
  let j := n-(a+1)
  have hj : n-a=j+1 := by dsimp [j]; omega
  have hd : d ≤ j+1 := by omega
  rw [hj] at h
  have he : (j.choose d:ℝ)*↑(j+1:ℕ) = ((j+1).choose d:ℝ)*↑(j+1-d:ℕ) := by
    exact_mod_cast Nat.choose_mul_succ_eq j d
  rw [Nat.cast_sub hd] at he
  rw [shifted,if_pos (by omega : a+1 ≤ n),shifted,if_pos (by omega : a ≤ n),hj]
  change (j.choose d:ℝ) ≤ (1-x)*↑((j+1).choose d)
  apply le_of_mul_le_mul_right _ (show 0 < (↑(j+1:ℕ) : ℝ) by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) ((j+1).choose d))]

theorem short_shift (hx : 0 ≤ x) (hu : x ≤ 1) (h : (↑(n-a) : ℝ)*x ≤ d) (t : ℕ) :
    shifted n d (a+t) ≤ (1-x)^t*shifted n d a := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hw : (↑(n-(a+t)) : ℝ)*x ≤ d :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : n-(a+t) ≤ n-a)) hx).trans h
    rw [← Nat.add_assoc,pow_succ',mul_assoc]
    exact (short_step hu hw).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hu))

theorem short_invariant (hp : 2 ≤ (p:ℝ)*x) (hn : (n:ℝ)*x ≤ d) (i : ℕ) :
    (↑(n-i*p) : ℝ)*x ≤ (↑(d-2*i) : ℝ) := by
  rcases le_or_gt (i*p) n with hi|hi
  · rw [Nat.cast_sub hi,Nat.cast_mul]
    have he : (d:ℝ) ≤ ↑(d-2*i:ℕ)+(2:ℝ)*i := by
      exact_mod_cast (by omega : d ≤ d-2*i+2*i)
    linarith only [he,hn,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) i)]
  rw [Nat.sub_eq_zero_of_le hi.le,Nat.cast_zero,zero_mul]
  exact Nat.cast_nonneg _

end Patterns.Weighted.AxisFlow
