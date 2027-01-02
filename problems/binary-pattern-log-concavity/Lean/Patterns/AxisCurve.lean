import Patterns.AxisRoot

/-!
# Discrete curvature of the first correction

This is the bounded branch of the same fractional iteration as in
AxisFraction, indexed by m = j + 1. The extra initial value v₀ = 0
makes the difference identities valid from the first lattice point.
-/

noncomputable section
namespace Patterns.Weighted.Axis.Curve
open Set

def dd (f : ℕ → ℝ) (n : ℕ) : ℝ := f (n+2) - 2*f (n+1) + f n

def v (y : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => lower n y

def q (y : ℝ) (n : ℕ) : ℝ := (y - v y n ^ 2) / (1 - v y n ^ 2)

variable {y : ℝ}

theorem v_step (y : ℝ) (n : ℕ) : v y (n+1) = (y + v y n)/(1 + v y n) := by
  cases n
  · simp [v,lower]
  · rfl

theorem v_nonneg (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) : 0 ≤ v y n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact (lower_mem ⟨hy.1.le,hy.2.le⟩ n).1

theorem v_sq (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) : v y n ^ 2 < y := by
  induction n with
  | zero => simpa [v] using hy.1
  | succ n ih =>
    have hn := v_nonneg hy n
    rw [v_step,div_pow,div_lt_iff₀ (by positivity)]
    linarith only [mul_pos (sub_pos.mpr hy.2) (sub_pos.mpr ih)]

theorem v_bound (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) : 2*v y n < 1+y := by
  linarith only [v_sq hy n,sq_nonneg (v y n-1)]

theorem v_lt (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) : v y n < 1 := by
  linarith only [v_bound hy n,hy.2]

theorem v_prev (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    v y n = (v y (n+1)-y)/(1-v y (n+1)) := by
  have h := (eq_div_iff (by have := v_nonneg hy n; positivity)).mp (v_step y n)
  apply (eq_div_iff (sub_pos.mpr (v_lt hy _)).ne').mpr
  linarith only [h]

theorem v_inc (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    v y n < v y (n+1) ∧ v y (n+1) - v y n ≤ y := by
  have hn := v_nonneg hy n
  rw [v_step]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [v_sq hy n]
  · linarith only [div_le_self (add_nonneg hy.1.le hn) (le_add_of_nonneg_right hn :
      (1:ℝ) ≤ 1+v y n)]

theorem q_bounds (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) : 0 < q y n ∧ q y n ≤ y := by
  have h := v_sq hy n
  have ht := sub_pos.mpr (h.trans hy.2)
  refine ⟨div_pos (sub_pos.mpr h) ht, (div_le_iff₀ ht).mpr ?_⟩
  linarith only [mul_nonneg (sub_nonneg.mpr hy.2.le) (sq_nonneg (v y n))]

theorem q_dec (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) : q y (n+1) ≤ q y n := by
  unfold q
  rw [div_le_div_iff₀ (sub_pos.mpr ((v_sq hy _).trans hy.2))
    (sub_pos.mpr ((v_sq hy _).trans hy.2))]
  have hs := pow_le_pow_left₀ (v_nonneg hy n) (v_inc hy n).1.le 2
  linarith only [mul_nonneg (sub_nonneg.mpr hy.2.le) (sub_nonneg.mpr hs)]

theorem v_dd (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    dd (v y) n = -2 * v y (n+1) * q y (n+1) := by
  have hn := v_nonneg hy (n+1)
  have hl := sub_pos.mpr (v_lt hy (n+1))
  unfold dd q
  rw [v_step y (n+1),v_prev hy n,show 1-v y (n+1)^2 = (1-v y (n+1))*(1+v y (n+1)) by ring]
  field_simp
  ring

theorem v_dd_lower (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    -y*(1+y) ≤ dd (v y) n := by
  rw [v_dd hy]
  have h := mul_le_mul (v_bound hy (n+1)).le (q_bounds hy (n+1)).2
    (q_bounds hy _).1.le (add_pos one_pos hy.1).le
  linarith only [h]

theorem v_ddd (hy : y ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    -2*y^2 ≤ dd (v y) (n+1) - dd (v y) n := by
  rw [v_dd hy,v_dd hy]
  have hs := mul_le_mul (v_inc hy (n+1)).2 (q_bounds hy (n+1)).2 (q_bounds hy _).1.le hy.1.le
  linarith only [hs,mul_le_mul_of_nonneg_left (q_dec hy (n+1)) (v_nonneg hy (n+2))]

end Patterns.Weighted.Axis.Curve
