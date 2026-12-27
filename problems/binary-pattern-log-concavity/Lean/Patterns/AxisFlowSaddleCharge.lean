import Patterns.AxisFlowSaddleReserve
import Patterns.AxisFlowShortLog

/-!
# Three quarters of the width pay for the binomial estimate

Use the unrounded power of one minus the density.
Bounding it first by an exponential of the density
would lose precision at very small radius.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Set

variable {P K p n k r s a b i j : ℕ} {x y z w v d t e q u g l : ℝ}

theorem reserved_discount (hx : 0 < x) (hu : x < 1) (hw : 280 ≤ w)
    (hl : w^10*x^p ≤ 1) (hy : 0 < y) (hy' : Real.log y ≤ 6*Real.log w) :
    y*discount p (p/4) (reservedStep x) ≤ 1 := by
  have hw' : 0 < w := by linarith only [hw]
  have hh := Real.log_le_log (by positivity) hl
  rw [Real.log_mul (by positivity) (by positivity),Real.log_one,Real.log_pow,
    Real.log_pow,Nat.cast_ofNat] at hh
  have hn := sub_pos.mpr (reserved_range hx hu).2
  have ht : 3*(p:ℝ) ≤ 4*↑(p-p/4:ℕ) := by exact_mod_cast (by omega : 3*p ≤ 4*(p-p/4))
  unfold discount
  rw [← Real.log_le_log_iff (by positivity) one_pos,Real.log_one,
    Real.log_mul hy.ne' (by positivity),Real.log_pow]
  linarith only [hh,hy',mul_le_mul_of_nonneg_left (reserved_log hx hu)
      (Nat.cast_nonneg (α:=ℝ) (p-p/4)),
    mul_le_mul_of_nonpos_right ht (Real.log_nonpos hx.le hu.le)]

theorem reserved_cost (hp : 55 ≤ p) (hk : 278 ≤ k)
    (hz : 0 < z) (hl : z/(p:ℝ)^2 ≤ 85*((k:ℝ)+2)^2) :
    Real.log (charge k (z/((p/4).choose 2:ℝ))) ≤ 6*Real.log ((k:ℝ)+2) := by
  have hv : 0 < (p:ℝ)^2 := by
    have : 0 < p := by omega
    positivity
  have hh : 0 < ((p/4).choose 2:ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ p/4 by omega)
  apply charge_limit hk (by positivity)
  rw [div_le_iff₀ hv] at hl
  rw [div_le_iff₀ hh]
  linarith only [hl,mul_le_mul_of_nonneg_left (quarter_choose hp)
    (sq_nonneg ((k:ℝ)+2))]

end Patterns.Weighted.AxisFlow
