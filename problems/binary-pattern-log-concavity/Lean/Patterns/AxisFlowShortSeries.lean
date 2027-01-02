import Patterns.AxisFlowShortTax

/-!
# Bounds for the finite series

A finite geometric sum suffices. All estimates are
written without dividing by the binomial bound, so
there is no need to assume positive support here.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Space Finset

variable {p s n r d a b i j t k l m : ℕ} {x y q z E L U : ℝ}

theorem short_geometric (hq : 0 ≤ q) (t : ℕ) :
    (1-q)*(∑ i ∈ range t, q^i) ≤ 1 := by
  have he : (1-q)*(∑ i ∈ range t, q^i) = 1-q^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,mul_add,ih,pow_succ]
      ring
  exact he.le.trans (sub_le_self _ (pow_nonneg hq _))

theorem series_upper (hb : b ≤ 1) (hr : 1 ≤ r) (hm : r ≤ m) (hs : 1 ≤ s)
    (ht : 2 ≤ t) (hp : t ≤ p) (hx : 0 ≤ x) (hu : x ≤ 1) (hz : 0 ≤ z)
    (hl : 2 ≤ (p:ℝ)*x) (hn : (n:ℝ)*x ≤ ↑(s+r:ℕ)) (ha : allowanceAt p t m x z ≤ 1) :
    (1-allowanceAt p t m x z)*series p b s n r b (r/2) z ≤ shifted n (s+r) 0 := by
  have he (i : ℕ) (hi : i ∈ range (r/2+1)) :=
    upper_dimer hb hr hm hs ht hp hx hu hz hl hn (show 2*i ≤ r by
      have := mem_range.mp hi
      omega)
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum he) (sub_nonneg.mpr ha))
  rw [← sum_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (short_geometric (allowance_nonnegative hu hz p t m) _)
    (LongPattern.shift_nonnegative _ _ _)).trans_eq (one_mul _)

theorem series_lower (hb : b ≤ 1) (hr : 1 ≤ r) (hm : r ≤ m)
    (hx : 0 ≤ x) (hu : x ≤ 1) (hz : 0 ≤ z) (hn : (n:ℝ)*x ≤ ↑(s+r:ℕ)) (p : ℕ) :
    (1-allowanceAt p t m x z)*shifted n (s+r) 0 ≤ series p b s n r b (r/2) z := by
  apply le_trans _ ((plain_lower hb hr _ _ _).trans (plain_series hz _ _ _ _ _ _ _))
  have ht := short_shift hx hu (a:=0) (d:=s+r) (n:=n) (by simpa only [Nat.sub_zero] using hn) (p-t)
  have hs := (LongPattern.shift_anti n (s+r) (show 0+(p-t) ≤ p by omega)).trans ht
  rw [sub_mul,one_mul]
  apply sub_le_sub_left
  apply le_trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) r))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (allowance_walk hu hz hm p t) (LongPattern.shift_nonnegative _ _ _)

end Patterns.Weighted.AxisFlow
