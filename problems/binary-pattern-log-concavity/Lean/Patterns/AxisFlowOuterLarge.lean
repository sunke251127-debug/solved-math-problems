import Patterns.AxisFlowOuterScale

/-!
# An explicit scale bound for large scores

Compare eleventh powers after squaring the
width estimate. The remaining numerical test
has only integers.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem outer_large (hw : 5000000 ≤ w) (hq : 0 ≤ q)
    (hh : q^11 ≤ 55^22*w^2) : q^2 ≤ 512*w := by
  have hp : 0 < w := by linarith only [hw]
  apply le_of_pow_le_pow_left₀ (by decide : (11:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul,mul_comm (2:ℕ) 11,pow_mul]
  have hs : (55:ℝ)^44 ≤ 512^11*w^7 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hw 7) (by norm_num : (0:ℝ) ≤ 512^11))
    norm_num
  apply (pow_le_pow_left₀ (by positivity) hh 2).trans
  exact le_trans (le_of_eq (by ring : (55^22*w^2)^2=55^44*w^4))
    ((mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ w^4)).trans_eq (by ring))

theorem SaddlePoint.outer_large (h : SaddlePoint c z x) (hr : h.range)
    (hk : 5000000 ≤ c.k) : outerScale c.p x^2 ≤ 512*((c.k:ℝ)+3) := by
  have hh : (5000000:ℝ) ≤ c.k := by exact_mod_cast hk
  have hp := outer_scale_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2
  have ht := AxisFlow.outer_large (show 5000000 ≤ (c.k:ℝ)+2 by linarith only [hh])
    hp.le (h.outer_scale hr)
  linarith only [ht]

end Patterns.Weighted.AxisFlow
