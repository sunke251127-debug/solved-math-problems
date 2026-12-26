import Patterns.DensityLength

/-!
# A uniform geometric-sum bound for the density profile

Write S = 1 + x + ... + x^(p-1). Pairing the extreme powers
gives x S² ≥ p² x^p. Using two possibly different truncations
retains the sharp integer split into floor and ceiling halves.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Patterns.Density

def series (p : ℕ) (x : ℝ) := (1 - x^p)/(1-x)

variable {p r s : ℕ} {x z : ℝ}

theorem series_pos (hp : 0 < p) (hx : 0 < x) (h : x < 1) : 0 < series p x :=
  div_pos (sub_pos.mpr (pow_lt_one₀ hx.le h hp.ne')) (sub_pos.mpr h)

theorem series_mono (hr : r ≤ p) (hx : 0 < x) (h : x < 1) :
    series r x ≤ series p x :=
  div_le_div_of_nonneg_right (sub_le_sub_left
    (pow_le_pow_of_le_one hx.le h.le hr) 1) (sub_pos.mpr h).le

theorem series_succ (p : ℕ) (h : x < 1) : series (p+1) x = 1 + x * series p x := by
  unfold series
  rw [pow_succ]
  have he := sub_pos.mpr h
  field_simp
  ring

theorem series_pair (p : ℕ) (h : x < 1) :
    series (p+2) x = 1 + x * series p x + x^(p+1) := by
  unfold series
  rw [pow_add, pow_succ]
  have he := sub_pos.mpr h
  field_simp
  ring

private lemma pair_bound (p : ℕ) (hx : 0 < x) (h : x < 1) :
    p * Real.sqrt x ^ p ≤ Real.sqrt x * series p x := by
  have he := Real.sq_sqrt hx.le
  have hb : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  induction p using Nat.twoStepInduction with
  | zero => simp [series]
  | one =>
    rw [series_succ _ h]
    simp [series]
  | more p ih _ =>
    have ht : (Real.sqrt x ^ (p+1))^2 = x^(p+1) := by
      rw [← pow_mul, mul_comm (p+1) 2, pow_mul, he]
    have hi : 2 * Real.sqrt x ^ (p+1) ≤ 1 + x^(p+1) := by
      rw [← ht]
      nlinarith [sq_nonneg (1 - Real.sqrt x ^ (p+1))]
    rw [series_pair _ h, Nat.cast_add, Nat.cast_ofNat, pow_add, he]
    rw [pow_succ] at hi
    linarith only [mul_le_mul_of_nonneg_left ih hx.le,
      mul_le_mul_of_nonneg_left hi hb, congrArg (fun a => 2 * Real.sqrt x ^ p * a) he]

theorem series_square (p : ℕ) (hx : 0 < x) (h : x < 1) :
    (p:ℝ)^2 * x^p ≤ x * series p x ^ 2 := by
  have he := pow_le_pow_left₀ (by positivity) (pair_bound p hx h) 2
  rwa [mul_pow, mul_pow, ← pow_mul, mul_comm p 2, pow_mul, Real.sq_sqrt hx.le] at he

theorem series_fourth (hrs : r + s = p) (hx : 0 < x) (h : x < 1) :
    ((r:ℝ) * s)^2 * x^p ≤ x^2 * series p x ^ 4 := by
  have aux (n : ℕ) (hn : n ≤ p) : (n:ℝ)^2 * x^n ≤ x * series p x ^ 2 := by
    rcases n.eq_zero_or_pos with rfl|hn'
    · simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
      positivity
    exact (series_square n hx h).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (series_pos hn' hx h).le (series_mono hn hx h) 2) hx.le)
  have hh := mul_le_mul (aux r (by omega)) (aux s (by omega)) (by positivity) (by positivity)
  rw [← hrs,pow_add]
  rw [← hrs] at hh
  linarith only [hh]

theorem series_geom (p : ℕ) (hx : 0 < x) (h : x < 1) :
    series p x ≤ 1 + geom x := by
  unfold series geom
  have hh := sub_pos.mpr h
  field_simp
  linarith only [pow_pos hx p]

theorem series_mean (hp : 0 < p) (hx : 0 < x) (h : x < 1) :
    series p x ≤ 2 * (1 + mean p x) := by
  have hs := series_pos (show 0 < 2*p by omega) hx h
  have hh : (2 * (p:ℝ) * x^p)^2 ≤ series (2*p) x ^ 2 := by
    have h' := (series_square (2*p) hx h).trans
      (mul_le_of_le_one_left (sq_nonneg _) h.le)
    rw [Nat.cast_mul,Nat.cast_ofNat,pow_mul'] at h'
    rwa [mul_pow]
  have hl : 2 * (p:ℝ) * x^p ≤ series (2*p) x := le_of_sq_le_sq hh hs.le
  have h₁ := sub_pos.mpr h
  have h₂ := sub_pos.mpr (pow_lt_one₀ hx.le h hp.ne')
  unfold series mean geom at *
  rw [pow_mul'] at hl
  field_simp at hl ⊢
  linarith only [hl]

theorem series_bound (hp : 0 < p) (hx : 0 < x) (h : x < 1) :
    series p x ^ 2 ≤ 2 * (1 + geom x) * (1 + mean p x) := by
  have hh := mul_le_mul (series_geom p hx h) (series_mean hp hx h)
    (series_pos hp hx h).le (by have := geom_pos hx h; positivity)
  linarith only [hh]

end Patterns.Weighted.LocalAxis
