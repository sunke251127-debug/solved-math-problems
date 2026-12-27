import Patterns.AxisPressureMonomial

/-!
# A power bound for the small starting parameters

A single rational base raised to P dominates the root
ratio at the trial scale 1513/P. The exponent can then be
estimated using only the product of the two cutoffs.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

variable {P n : ℕ}

theorem linear_base (P : ℕ) :
    1-(P:ℝ)/1600 ≤ (1599/1600:ℝ)^P := by
  induction P with
  | zero => norm_num
  | succ P ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith only [Nat.cast_nonneg (α:=ℝ) P,
      mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1599/1600)]

theorem offset_ratio (hp : 1 ≤ P) (hu : P ≤ 55) :
    ratioRoot (1513/P) ≤ (1599/1600:ℝ)^P := by
  have hh : (P:ℝ) ≤ 55 := by exact_mod_cast hu
  have h : 0 < (P:ℝ) := by positivity
  apply le_trans _ (linear_base P)
  have he : ratioRoot (1513/P) = 1513/(1513+(P:ℝ)) := by
    rw [ratioRoot]
    field_simp <;> ring
  rw [he,div_le_iff₀ (by positivity)]
  nlinarith

theorem product_rate (hn : 45000 ≤ n) :
    (n:ℝ)^2*(1599/1600:ℝ)^n < 1/500 := by
  induction n,hn using Nat.le_induction with
  | base =>
    have ht : (1599/1600:ℝ)^100 ≤ 47/50 := by norm_num
    have hh : (47/50:ℝ)^50 ≤ 46/1000 := by norm_num
    have hm := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (1599/1600:ℝ)^100) ht 50
    have hu := pow_le_pow_left₀ (by positivity) (hm.trans hh) 9
    rw [show 45000=(100*50*9:ℕ) by decide,pow_mul,pow_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
    norm_num
  | succ n hn ih =>
    have hh : (45000:ℝ) ≤ n := by exact_mod_cast hn
    have hx : ((n:ℝ)+1)^2*(1599/1600) ≤ (n:ℝ)^2 := by
      nlinarith only [sq_nonneg ((n:ℝ)-45000),hh]
    apply lt_of_le_of_lt _ ih
    rw [Nat.cast_succ,pow_succ (1599/1600:ℝ) n,mul_comm ((1599/1600:ℝ)^n),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (by positivity)

theorem offset_power (hp : 1 ≤ P) (hu : P ≤ 55) (hn : 45000 ≤ P*n) :
    (n:ℝ)^2*ratioRoot (1513/P)^n < 1/500 := by
  have hr := (ratio_range (by positivity : (0:ℝ) < 1513/P)).1
  have hh : (n:ℝ) ≤ ((P*n:ℕ):ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left n (show 0 < P from hp)
  apply lt_of_le_of_lt _ (product_rate hn)
  rw [pow_mul (1599/1600:ℝ)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hh 2)
    (pow_le_pow_left₀ hr.le (offset_ratio hp hu) n) (by positivity) (by positivity)

end Patterns.Weighted.AxisPressure
