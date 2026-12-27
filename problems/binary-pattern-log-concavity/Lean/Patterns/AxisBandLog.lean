import Patterns.AxisBandFactor
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Logarithmic derivative on the reciprocal axis

The logarithmic derivative is a sum of positive decreasing
fractions. Its product with the reciprocal weight is bounded
by the degree, with no loss depending on the score ceiling.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Slope Filter Topology

variable {x y : ℝ}

def logSum : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | m+1 => fun x => logSum m x + speed m x / factor m x

theorem logSum_nonneg (hx : 0 ≤ x) (m : ℕ) : 0 ≤ logSum m x := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    exact add_nonneg ih (div_pos (speed_pos hx m) (factor_pos hx m)).le

theorem logSum_anti (hx : 0 ≤ x) (h : x ≤ y) (m : ℕ) :
    logSum m y ≤ logSum m x := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    exact add_le_add ih (div_le_div₀ (speed_pos hx m).le (speed_anti hx h m)
      (factor_pos hx m) (factor_mono hx h m))

theorem speed_bound (hx : 0 ≤ x) (m : ℕ) : x * speed m x ≤ factor m x - 1 := by
  induction m with
  | zero => simp only [speed,factor]; linarith
  | succ m ih =>
    have hf := factor_pos hx m
    have he : x * speed m x / (factor m x)^2 ≤ 1-(factor m x)⁻¹ := by
      rw [div_le_iff₀ (sq_pos_of_pos hf),
        show (1-(factor m x)⁻¹)*(factor m x)^2 =
          (factor m x - 1)*factor m x by field_simp]
      nlinarith only [ih,sq_nonneg (factor m x-1)]
    rw [speed,factor,mul_add,mul_one,← mul_div_assoc]
    linarith only [he]

theorem degree_bound (hx : 0 ≤ x) (m : ℕ) : x * logSum m x ≤ m := by
  induction m with
  | zero => simp [logSum]
  | succ m ih =>
    have hf := factor_pos hx m
    have hh : x * speed m x / factor m x ≤ 1 := by
      rw [div_le_iff₀ hf,one_mul]
      linarith only [speed_bound hx m]
    rw [logSum,mul_add,← mul_div_assoc,Nat.cast_succ]
    exact add_le_add ih hh

theorem factor_deriv (hx : 0 ≤ x) (m : ℕ) :
    HasDerivAt (factor m) (speed m x) x := by
  have h : HasDerivAt (fun u : ℝ => 2+u) 1 x := (hasDerivAt_id' x).const_add (2:ℝ)
  induction m with
  | zero => exact h
  | succ m ih =>
    have hd := ih.inv (factor_pos hx m).ne'
    change HasDerivAt (factor (m+1)) (1 + speed m x / (factor m x)^2) x
    rw [show 1 + speed m x / (factor m x)^2 =
      1 - (-speed m x) / factor m x ^ 2 by ring]
    exact h.sub hd

theorem odd_deriv (hx : 0 < x) (m : ℕ) :
    HasDerivAt (fun u => odd u m) (odd x m * logSum m x) x := by
  induction m with
  | zero =>
    simpa [odd,rest,logSum] using (hasDerivAt_const x (1:ℝ))
  | succ m ih =>
    have hf := factor_pos hx.le m
    have he : odd x (m+1) * logSum (m+1) x =
        odd x m * logSum m x * factor m x + odd x m * speed m x := by
      rw [factor_step hx.le,logSum]
      field_simp
    rw [he]
    apply (ih.mul (factor_deriv hx.le m)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with u hu
    exact factor_step (show 0 < u from hu).le m

end Patterns.Weighted.AxisBand
