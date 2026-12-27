import Patterns.RatioLower

/-!
# A bound on the spread with one extra factor

The block of p factors dominates a p-th power. Reserve the
last factor and use the quadratic estimate on the first p−1.
This avoids an upper bound on the score in terms of p.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Ratio

variable {p : ℕ} {x y r t : ℝ}

theorem step_le (hy : 0 < y) (hx : y ≤ x) (ht : 0 ≤ t) :
    step x t ≤ step y t := by
  rw [step,step,div_le_div_iff₀ (hy.trans_le hx) hy]
  linarith only [mul_nonneg ht (sub_nonneg.mpr hx)]

theorem block_lower (hy : 0 < y) (ht : 0 ≤ t) (hx : y+p ≤ x) :
    step x t ^ p ≤ block y t p := by
  have hh : 0 < x := lt_of_lt_of_le (by positivity) hx
  induction p with
  | zero => simp [block]
  | succ p ih =>
    rw [pow_succ,block_end]
    rw [Nat.cast_succ] at hx
    exact mul_le_mul (ih (by linarith)) (step_le (by positivity) (by linarith) ht)
      (step_pos hh ht).le (block_pos hy ht _).le

theorem reserve (hr : 1 < r) (n : ℕ) :
    r * spread (r^n) < spread (r^(n+1)) := by
  have hr' := zero_lt_one.trans hr
  have hp : 0 < r^n := by positivity
  have he : 0 < (r-1)*(2*r*(r^n-1)+(r-1)) := by
    have ht : 0 ≤ r^n-1 := sub_nonneg.mpr (one_le_pow₀ hr.le)
    have hd := sub_pos.mpr hr
    positivity
  rw [spread,spread,pow_succ]
  field_simp
  linarith only [he]

theorem power_lower (hr : 1 < r) (hp : 2 ≤ p) :
    ((p:ℝ)-1)^2*(r-1)^2 < spread (r^p) := by
  obtain ⟨n,rfl⟩ : ∃ n, p=n+1 := ⟨p-1,by omega⟩
  have h : (n:ℝ)^2 * spread r ≤ spread (r^n) := by
    rcases (by omega : n=1 ∨ 2 ≤ n) with rfl|hn
    · simp
    exact (powers hr hn).le
  have hr' := zero_lt_one.trans hr
  calc
    _ = r*((n:ℝ)^2*spread r) := by
      rw [Nat.cast_succ,add_sub_cancel_right,spread_eq hr']
      field_simp
    _ ≤ r*spread (r^n) := mul_le_mul_of_nonneg_left h hr'.le
    _ < _ := reserve hr n

end Patterns.Weighted.FixedRate
