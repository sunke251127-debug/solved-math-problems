import Patterns.AxisFlowBellReal

/-!
# A narrow central window for a uniform range of scores

The eleventh-power tilt estimate gives a small
angular width at every pattern length. The
threshold does not use the pressure profile.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_threshold (hr : 10^18 ≤ y) (hx : 0 ≤ x)
    (hh : x^11 ≤ 55^22*(3/2*y)^2) :
    400000^2*x ≤ y := by
  have hy : 0 < y := by linarith only [hr]
  apply le_of_pow_le_pow_left₀ (by decide : (11:ℕ) ≠ 0) hy.le
  rw [mul_pow]
  have hn : (400000^2)^11*55^22*(3/2)^2 ≤ y^9 :=
    (by norm_num : ((400000:ℝ)^2)^11*55^22*(3/2)^2 ≤ (10^18)^9).trans
      (pow_le_pow_left₀ (by norm_num) hr 9)
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ((400000:ℝ)^2)^11)).trans
  linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg y)]

theorem SaddlePoint.bell_threshold (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) : 400000*(c.p:ℝ) ≤ waveSD c z x := by
  have hk' : (1000000000000000000:ℝ) ≤ c.k := by exact_mod_cast hk
  have hr' : (c.k:ℝ) ≤ slotsAt c := Nat.cast_le.mpr (slot_range c).1
  have hh : 10^18 ≤ (slotsAt c:ℝ) := by linarith only [hk',hr']
  have hv := outer_var_pos h.center.1.1 h.center.1.2
  have hn : (c.k:ℝ)+2 ≤ 3/2*(slotsAt c:ℝ) := by linarith only [hh,hr']
  have ht := AxisFlow.bell_threshold hh (outer_scale_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2).le
    ((h.outer_scale hr).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hn 2) (by positivity)))
  rw [outerScale,← mul_div_assoc,div_le_iff₀ hv] at ht
  apply le_of_sq_le_sq _ h.sd_pos.le
  rw [mul_pow,h.sd_square]
  exact ht.trans (mul_le_mul_of_nonneg_left
    (by rw [outer_var_eq h.center.1.2]; exact h.free_le) (slots_pos c).le)

end Patterns.Weighted.AxisFlow
