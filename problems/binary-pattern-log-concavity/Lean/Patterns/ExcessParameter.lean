import Mathlib.Data.Real.Sqrt
import Patterns.ExcessGap

/-!
# The scale and excess of a literal center

When the excess is below three the right row has no support.
Otherwise the shift is an equality of natural numbers. The
parameter is written as a quotient of square roots to facilitate
exact cancellation.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Axis Joint

variable {c : Center} {z : ℝ} {m : ℕ}

def excess (c : Center) := 2*c.n - (2*S c c.k + R c c.k + offset c)

def parameter (c : Center) (z : ℝ) := Real.sqrt c.k / (2*Real.sqrt z)

def loss (c : Center) (z : ℝ) := -c.gap z / z

theorem small (hc : c.p=1) (hz : 0 < z) (h : excess c < 3) : loss c z < 0 := by
  have he : 2*c.n < 2*S c (c.k+1) + R c (c.k+1) + offset c := by
    unfold excess S R at h
    unfold S R
    omega
  have hh := empty hc hz.le (by omega : 1 ≤ c.k+1) he
  rw [loss,Center.gap,hh,mul_zero,zero_div,sub_zero,mul_one]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hz

theorem at_excess (h : 3 ≤ m) (he : excess c = m) : At c c.k m := by
  unfold excess at he
  unfold At
  omega

theorem param_pos (c : Center) (hz : 0 < z) : 0 < parameter c z := by
  have hk : 0 < c.k := c.hk
  unfold parameter
  positivity

theorem square (c : Center) (hz : 0 < z) : 4 * parameter c z ^ 2 = (c.k:ℝ)/z := by
  rw [parameter,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg c.k),Real.sq_sqrt hz.le]
  field_simp <;> norm_num

theorem scaling (hc : c.p=1) (hz : 0 < z) (he : excess c=m)
    (hm : 3 ≤ m) (hk : m+4 < c.k) :
    loss c z = rate (edge c) (R c c.k) (S c c.k) m (c.k:ℝ)⁻¹ (parameter c z) := by
  have hk' : 0 < (c.k:ℝ) := by exact_mod_cast (show 0 < c.k from c.hk)
  have hr : m+4 < R c c.k := hk.trans_le (Nat.le_add_right _ _)
  have hh := identity hc (Real.sqrt_pos.2 hz) (Real.sqrt_pos.2 hk')
    (Real.sq_sqrt hk'.le).symm (at_excess hm he) hm hr
  rw [Real.sq_sqrt hz.le,Real.sq_sqrt hk'.le] at hh
  exact hh

end Patterns.Weighted.Excess
