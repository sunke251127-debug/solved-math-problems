import Patterns.DimerCapacity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Binomial normalization to every real exponent at most one.
The strength of the inequality is monotone in this exponent. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset Conv Length Dimer
local infixr:67 " ⊛ " => convolve

private theorem choose_real (m k : ℕ) (h : k ≤ m) :
    (m.choose (k+1):ℝ)*((k:ℝ)+1)=(m.choose k:ℝ)*((m:ℝ)-k) := by
  have ht := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq m k)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub h] at ht
  exact ht

private theorem cross_choose (m n k : ℕ) (hm : k < m) (hmn : m < n) :
    ((m.choose k:ℝ)*n.choose (k+1))/((n.choose k:ℝ)*m.choose (k+1))=
      ((n:ℝ)-k)/((m:ℝ)-k) := by
  have hv : 0 < (m:ℝ)-k := sub_pos.mpr (by exact_mod_cast hm)
  have hx : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (show k ≤ n by omega)
  have hy : (0:ℝ) < m.choose (k+1) := by exact_mod_cast Nat.choose_pos hm
  rw [div_eq_div_iff (mul_pos hx hy).ne' hv.ne']
  linear_combination
    (m.choose (k+1):ℝ)*choose_real n k (by omega) -
    (n.choose (k+1):ℝ)*choose_real m k hm.le

private theorem power_ratio {m n k : ℕ} (hm : k < m) (hmn : m < n) {a : ℝ} (ha : a ≤ 1) :
    ((m.choose k:ℝ)^a*(n.choose (k+1):ℝ)^a)/((n.choose k:ℝ)^a*(m.choose (k+1):ℝ)^a) ≤
      ((n:ℝ)-k)/((m:ℝ)-k) := by
  rw [← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.div_rpow (by positivity) (by positivity),cross_choose m n k hm hmn]
  have h1 : (1:ℝ) ≤ ((n:ℝ)-k)/((m:ℝ)-k) := by
    rw [one_le_div (sub_pos.mpr (by exact_mod_cast hm : (k:ℝ) < m))]
    linarith only [show (m:ℝ) < n by exact_mod_cast hmn]
  exact (Real.rpow_le_rpow_of_exponent_le h1 ha).trans_eq (Real.rpow_one _)

private theorem scaled (a b c d u v t r x y : ℝ) (hu : 0 < u) (hv : 0 < v)
    (ht : 0 < t) (hr : 0 < r) (hx : 0 < x) (hab : 0 ≤ a*b)
    (he : t*r/(u*v) ≤ y/x) (hs : y*a*b < x*c*d) :
    a/u*(b/v) < c/t*(d/r) := by
  rw [← mul_div_mul_comm,← mul_div_mul_comm,div_lt_div_iff₀ (mul_pos hu hv) (mul_pos ht hr)]
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (mul_pos hu hv) hx).mp he) hab,
    mul_lt_mul_of_pos_right hs (mul_pos hu hv)]

variable (w : Family)

theorem rescaled_step (hp : 3 ≤ w.a+w.b) {a : ℝ} (ha : a ≤ 1) (m n k : ℕ)
    (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < w.words m k) (hy : 0 < w.words n (k+1)) :
    w.rescaled a n k*w.rescaled a m (k+1) <
      w.rescaled a m k*w.rescaled a n (k+1) := by
  have hn : 1 ≤ n := by omega
  rcases (LongRow.words_support w (by omega) m (k+1) hm).1.eq_or_lt with h|h
  · have hh : w.rescaled a m (k+1)=0 := by rw [rescaled,← h,zero_div]
    rw [hh,mul_zero]
    exact mul_pos ((w.rescaled_pos hp a _ _ hm).mpr hx) ((w.rescaled_pos hp a _ _ hn).mpr hy)
  have hu : k < w.capacity m := w.capacity_support hp hm h
  have hv := w.capacity_lt hm hmn
  have ht (i j : ℕ) (h : j ≤ i) : 0 < (i.choose j:ℝ)^a :=
    Real.rpow_pos_of_pos (by exact_mod_cast Nat.choose_pos h) _
  exact scaled _ _ _ _ _ _ _ _ _ _ (ht _ k (by omega)) (ht _ (k+1) hu)
    (ht _ _ hu.le) (ht _ _ (by omega)) (sub_pos.mpr (by exact_mod_cast hu))
    (mul_nonneg (LongRow.words_support w (by omega) _ _ hn).1 h.le)
    (power_ratio hu hv ha) (w.capacity_step hp m n k hm hmn hx hy)

theorem rescaled_tp (hp : 3 ≤ w.a+w.b) {a : ℝ} (ha : a ≤ 1) (m n k l : ℕ)
    (hm : 1 ≤ m) (hmn : m < n) (hkl : k < l) :
    w.rescaled a n k*w.rescaled a m l ≤ w.rescaled a m k*w.rescaled a n l ∧
    (w.rescaled a n k*w.rescaled a m l < w.rescaled a m k*w.rescaled a n l ↔
     0 < w.words m k ∧ 0 < w.words n l) :=
  w.lift_tp hp (w.rescaled a) (w.rescaled_nn hp a) (w.rescaled_pos hp a)
    (w.rescaled_step hp ha) m n k l hm hmn hkl

end Patterns.Weighted.Family
