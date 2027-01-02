import Patterns.HermiteRateMaximum

/-!
# A continuous extension for three-step losses

After cancelling the zero of the middle polynomial the rate
has a continuous extension through the origin. Replacing the
determinant by its constant term gives a decreasing majorant.
-/

noncomputable section
namespace Patterns.Weighted.HermiteRate
open Hermite Polynomial Filter Topology

variable {a b : ℝ}

def loss (e : Bool) (m : ℕ) (a : ℝ) :=
  4*a^2 * (value e a (m-3) * value e a (m+3) - value e a m ^ 2) / value e a m ^ 2

def extend (e : Bool) (r : ℕ) (a : ℝ) :=
  4 * (-(det e (index e r)).eval a) / ((reduced e r).eval a)^2

def majorant (e : Bool) (r : ℕ) (a : ℝ) :=
  4 * deficit r / ((reduced e r).eval a)^2

theorem via_det (e : Bool) (m : ℕ) (a : ℝ) :
    loss e m a = 4*a^2 * (-(det e m).eval a) / value e a m ^ 2 := by
  rw [loss,det_value,neg_sub]

theorem cancel (e : Bool) (r : ℕ) (ha : a ≠ 0) :
    loss e (index e r) a = extend e r a := by
  rw [via_det,factor,mul_pow,extend]
  rw [show 4*a^2 * (-(det e (index e r)).eval a) =
    a^2*(4 * (-(det e (index e r)).eval a)) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ha)

theorem at_zero (e : Bool) (r : ℕ) : extend e r 0 = bound e r := by
  rw [extend,origin,initial,neg_neg,reduced_zero,ratio]

theorem continuous (e : Bool) (r : ℕ) (ha : 0 ≤ a) :
    ContinuousAt (extend e r) a := by
  have hd : ContinuousAt (fun x => -(det e (index e r)).eval x) a :=
    (det e (index e r)).continuous.continuousAt.neg
  have hq : ContinuousAt (fun x => ((reduced e r).eval x)^2) a :=
    (reduced e r).continuous.continuousAt.pow 2
  unfold extend
  exact (continuousAt_const.mul hd).div hq (pow_ne_zero 2 (reduced_pos e r ha).ne')

theorem limit (e : Bool) (r : ℕ) :
    Tendsto (loss e (index e r)) (𝓝[>] 0) (𝓝 (bound e r)) := by
  rw [← at_zero]
  apply ((continuous e r (le_refl 0)).continuousWithinAt.tendsto).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (cancel e r (show 0 < x from hx).ne').symm

theorem majorizes (e : Bool) (r : ℕ) (ha : 0 ≤ a) :
    extend e r a ≤ majorant e r a := by
  have h := eval_mono (det_tail e _ (index_ge e r)) (le_refl 0) ha
  rw [origin,initial] at h
  have h' : -(det e (index e r)).eval a ≤ deficit r := by linarith only [h]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg _)

theorem majorant_zero (e : Bool) (r : ℕ) : majorant e r 0 = bound e r := by
  rw [majorant,reduced_zero,ratio]

theorem decreases (e : Bool) (r : ℕ) (ha : 0 ≤ a) (hb : a < b) :
    majorant e r b < majorant e r a :=
  div_lt_div_of_pos_left (mul_pos (by norm_num) (deficit_pos r))
    (sq_pos_of_pos (reduced_pos e r ha))
    (pow_lt_pow_left₀ (reduced_strict e r ha hb) (reduced_pos e r ha).le (by decide))

end Patterns.Weighted.HermiteRate
