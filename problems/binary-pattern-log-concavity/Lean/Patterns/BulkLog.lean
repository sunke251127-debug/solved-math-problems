import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Five terms of the convergent logarithm series give a one-sided
bound. Only the first four powers of the scaled radius are needed. -/

noncomputable section
namespace Patterns.Density.Barrier
open Real

def five (w : ℝ) := w + w^2/2 + w^3/3 + w^4/4 + w^5/5

def charge (Y s : ℝ) :=
  Y + (Y^2/2-2*Y)*s + (Y^3/3-Y^2)*s^2 + (Y^4/4-2*Y^3/3)*s^3

theorem log_lower {x : ℝ} (hx : 0 < x) (h : x < 1) : five (1-x) ≤ -log x := by
  have hd := sub_pos.mpr h
  have ht := hasSum_pow_div_log_of_abs_lt_one
    (show |1-x| < 1 by rw [abs_of_pos hd]; linarith)
  have hh := ht.summable.sum_le_tsum (Finset.range 5) (by intros; positivity)
  rw [ht.tsum_eq,sub_sub_cancel] at hh
  norm_num [Finset.sum_range_succ] at hh
  unfold five
  linarith only [hh]

theorem charge_le {Y s : ℝ} (hY : 11 ≤ Y) (hs : 0 < s) (hu : Y*s ≤ 1) :
    charge Y s ≤ (1/s-2)*five (Y*s) := by
  have h : 0 ≤ Y/5 - 1/2 - 2*Y*s/5 := by linarith
  have ht := mul_nonneg (show 0 ≤ Y^4*s^4 by positivity) h
  apply sub_nonneg.mp
  convert ht using 1
  unfold five charge
  field_simp
  ring

end Patterns.Density.Barrier
