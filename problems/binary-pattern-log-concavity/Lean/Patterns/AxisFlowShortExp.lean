import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Patterns.AxisFlowShortRatio

/-!
# From a power estimate to a length test

The reserved number of sites is flexible. If px is
less than two, even the constant 16 suffices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Space Finset

variable {p s n r d a b i j t k l m : ℕ} {x y q z E L U : ℝ}

def charge (k : ℕ) (y : ℝ) := 16*((k:ℝ)+2)^2*(1+y)

theorem charge_floor (k : ℕ) (hy : 0 ≤ y) : 16 ≤ charge k y := by
  have ht : (1:ℝ) ≤ ((k:ℝ)+2)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  unfold charge
  exact (le_mul_of_one_le_right (by norm_num) ht).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

theorem discount_exp (p t : ℕ) (hu : x ≤ 1) :
    discount p t x ≤ (Real.exp ((↑(p-t) : ℝ)*x))⁻¹ := by
  have he : 1-x ≤ Real.exp (-x) := by
    rw [sub_eq_add_neg,add_comm]
    exact Real.add_one_le_exp _
  apply (pow_le_pow_left₀ (sub_nonneg.mpr hu) he (p-t)).trans
  rw [← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
  exact le_of_eq (mul_neg _ _)

theorem charge_log (hx : 0 ≤ x) (hu : x ≤ 1) (hy : 0 ≤ y)
    (h : 2 ≤ (p:ℝ)*x → 1 < charge k y * discount p t x) :
    (↑(p-t) : ℝ)*x < Real.log (charge k y) := by
  have hf := charge_floor k hy
  have hc : 0 < charge k y := by linarith only [hf]
  rw [Real.lt_log_iff_exp_lt hc]
  rcases le_or_gt 2 ((p:ℝ)*x) with hp|hp
  · have ht := (h hp).trans_le (mul_le_mul_of_nonneg_left (discount_exp p t hu) hc.le)
    rwa [← div_eq_mul_inv,one_lt_div (Real.exp_pos _)] at ht
  have h₂ : Real.exp 2 ≤ 3^2 := by
    have hw := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 2
    rw [← Real.exp_nat_mul] at hw
    norm_num at hw ⊢
    exact hw
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le p t) :
    (↑(p-t) : ℝ) ≤ p) hx
  exact (Real.exp_lt_exp.mpr (ht.trans_lt hp)).trans_le
    (h₂.trans (by linarith only [hf]))

end Patterns.Weighted.AxisFlow
