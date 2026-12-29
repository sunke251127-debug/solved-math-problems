import Patterns.AxisFlowLargeCutoff

/-!
# Decay of the odd branch below the remote tail

Even at relative weight ten to the power thirty-two,
the first retained odd index supplies enough decay
to dominate a quadratic factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Switch Low

variable {P K J j n : ℕ} {c : Center} {x y z w b : ℝ}

theorem remote_log (hx : (10:ℝ)^18 ≤ x) :
    Real.log x ≤ 44*x/10^18 := by
  have hn : 0 < x := by linarith only [hx]
  have ht : 10^9 ≤ Real.sqrt x := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hn.le]
    linarith only [hx]
  have hp := Real.sqrt_pos.mpr hn
  have hl : Real.log x ≤ Real.log ((2*Real.sqrt x)^2) := by
    apply Real.log_le_log hn
    rw [mul_pow,Real.sq_sqrt hn.le]
    linarith only [hn]
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  have hu := mul_le_mul_of_nonneg_right ht hp.le
  rw [← sq,Real.sq_sqrt hn.le] at hu
  linarith only [hl,slope_log_bound ht,hu]

theorem remote_power (hn : 1000000000000000000 ≤ n) :
    (n:ℝ)^2*ratioRoot (10^16)^n ≤ 1/1000 := by
  have ht : (10:ℝ)^18 ≤ n := by
    norm_num
    exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith only [ht]
  have hr := (ratio_range (by norm_num : (0:ℝ) < 10^16)).1
  have hl : Real.log (ratioRoot (10^16)) ≤ -99/10^18 := by
    apply (Real.log_le_sub_one_of_pos hr).trans
    norm_num [ratioRoot]
  have hs : Real.log 1000 ≤ 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith only [Real.add_one_le_exp 1] : (2:ℝ) ≤ Real.exp 1) 10
    rw [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] at he
    linarith only [he]
  rw [le_div_iff₀ (by norm_num),← Real.log_le_log_iff (by positivity) one_pos,
    Real.log_mul (by positivity) (by norm_num),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_one,Nat.cast_ofNat]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (remote_log ht)
    (by norm_num : (0:ℝ) ≤ 2)) (mul_le_mul_of_nonneg_left hl hp.le)) hs).trans
  have hm : (1000000000000000000:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  norm_num
  linarith only [hm]

end Patterns.Weighted.AxisFlow
